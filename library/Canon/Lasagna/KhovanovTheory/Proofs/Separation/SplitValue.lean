/-
The value of a diagram made from a dotted cone.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RowMaps
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.UnknotClasses
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.Twist.Saddle.Critical

/-!
# A split in a dot ball

A diagram with one ball which is obtained from a dotted cone by filling the dot, and whose map
splits into two maps of surfaces of Euler characteristic `-1`, has a multiple of the map of the
dot as its map: it raises the quantum degree by `2`, and so does the dotted cone only for a
filling of the bidegree of a dot.

## Main results

* `Lasagna.Diagram.IsShellOf.eulerCharacteristic_eq`: a shell is homeomorphic to its cobordism.
* `Lasagna.Theory.IsKhRTwo.exists_totalMap_eq_smul_dotMap`: the value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric AlgebraicTopology

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The cone over a link is compact and of finite homology type, with Euler characteristic
`0`. -/
private theorem cone_euler (K : SphereLink) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsCompact (K.cone r) ∧ (∃ n, IsHomologyFinite (K.cone r) n) ∧
      eulerCharacteristic (K.cone r) = 0 := by
  have := isCompact_iff_compactSpace.1 (ShiftedTheory.isCompact_carrier K)
  have : ContractibleSpace (Icc r 1) := (convex_Icc r 1).contractibleSpace (nonempty_Icc.2 hr1.le)
  let f : K.carrier × Icc r 1 → EuclideanSpace ℝ (Fin 4) := fun q =>
    (q.2 : ℝ) • ((q.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  have hf : Continuous f := by fun_prop
  have hnorm : ∀ q, ‖f q‖ = (q.2 : ℝ) := fun q => by
    simp [f, norm_smul, abs_of_pos (hr.trans_le q.2.2.1)]
  have hi : Injective f := fun a b h => by
    have e : a.2 = b.2 := Subtype.ext (by rw [← hnorm a, ← hnorm b, h])
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) e
    simp only [f, e] at h
    exact smul_right_injective _ (hr.trans_le b.2.2.1).ne' h
  have hrange : range f = K.cone r := by
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.1.2, q.2, q.2.2, hq.symm⟩,
      fun ⟨p, hp, t, ht, hx⟩ => ⟨(⟨p, hp⟩, ⟨t, ht⟩), hx.symm⟩⟩
  let e := ((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)
  let h := ((ContinuousMap.HomotopyEquiv.refl K.carrier).prodCongr
    (ContractibleSpace.hequiv_unit (Icc r 1)).some).trans
      (Homeomorph.prodPUnit K.carrier).toHomotopyEquiv
  obtain ⟨n, hn, hχ⟩ := K.exists_isHomologyFinite_carrier
  exact ⟨hrange ▸ isCompact_range hf, ⟨n, (hn.of_homotopyEquiv h).of_homeomorph e⟩,
    (eulerCharacteristic_eq_of_homeomorph e).symm.trans
      ((eulerCharacteristic_eq_of_homotopyEquiv h).trans hχ)⟩

/-- A shell has the Euler characteristic of its cobordism. -/
theorem Diagram.IsShellOf.eulerCharacteristic_eq {K K' : SphereLink}
    {D : Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    (h : D.IsShellOf S) :
    eulerCharacteristic D.surface.carrier = eulerCharacteristic S.surface := by
  have := isCompact_iff_compactSpace.1 (show IsCompact S.surface from S.isCompact')
  let f : S.surface → EuclideanSpace ℝ (Fin 4) := fun q => shellPoint q
  have hf : Continuous f := contDiff_shellPoint.continuous.comp continuous_subtype_val
  have hi : Injective f := fun a b e => Subtype.ext (injOn_shellPoint
    (show -1 < (a : EuclideanSpace ℝ (Fin 3) × ℝ).2 by linarith [a.2.2.1])
    (show -1 < (b : EuclideanSpace ℝ (Fin 3) × ℝ).2 by linarith [b.2.2.1]) e)
  have hrange : range f = D.surface.carrier := by
    rw [h.2, image_eq_range]
  exact (eulerCharacteristic_eq_of_homeomorph ((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
    |>.trans (Homeomorph.setCongr hrange))).symm

namespace Theory

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}

/-- A label of the bidegree of a dot gives a multiple of the map of a dot. -/
private theorem IsKhRTwo.exists_dotMap_eq_smul (hA : A.IsKhRTwo) {K K' : SphereLink}
    (G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K')
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) {p : ℤ × ℤ}
    (hp : p = (0, ((2 : ℕ) : ℤ) - 1)) (u : A.space roundUnknot p) :
    ∃ c : F, A.dotMap G u = c • A.dotMap G x := by
  obtain ⟨⟨z, hz, hspan⟩, -⟩ := exists_isDot_and_spans_of_isKhRTwo hA
  obtain rfl : z = x := isDot_unique hA.hasUnlinkValues hz hx
  subst hp
  obtain ⟨-, h⟩ | ⟨c, hc⟩ := hspan _ u
  · exact absurd h (lt_irrefl _)
  obtain rfl : u = c • z := DirectSum.of_injective (β := fun q => A.space roundUnknot q) _
    (by simpa only [← DirectSum.lof_eq_of F, map_smul] using hc)
  refine ⟨c, DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.smul_apply]
  rw [dotMap_of, dotMap_of]
  have e := (A.evaluate G
      fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d).map_update_smul
    (fun b => match b with
      | none => z
      | some () => v) none c z
  simp only [← DirectSum.lof_eq_of F, ← map_smul]
  refine congrArg _ ((congrArg _ (funext fun b => ?_)).trans (e.trans (congrArg (c • ·)
    (congrArg _ (update_eq_self _ _)))))
  rcases b with _ | ⟨⟩
  · rw [update_self]
    rfl
  · rw [update_of_ne (by simp)]

/-- **A split in a dot ball is a multiple of a dot.**  If a diagram is a dotted cone with the dot
filled and its map is a composite through two surfaces of Euler characteristic `-1`, its map is a
multiple of that of the dot. -/
theorem IsKhRTwo.exists_totalMap_eq_smul_dotMap (hA : A.IsKhRTwo) {K M : SphereLink}
    {C E : Diagram (fun _ : Unit => K) K} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hCc : C.surface.carrier = K.cone r)
    {F₀ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (hF : C.IsDottedOn F₀) {D : Diagram (fun e : Empty => e.elim) roundUnknot}
    (hins : IsInsertion D F₀.ball F₀.surface (Sum.elim (fun e : Empty => e.elim) E.ball) E.surface)
    {D₁ : Diagram (fun _ : Unit => K) M} {D₂ : Diagram (fun _ : Unit => M) K}
    (hcomp : A.totalMap E = A.totalMap D₂ ∘ₗ A.totalMap D₁)
    (h₁ : eulerCharacteristic D₁.surface.carrier = -1)
    (h₂ : eulerCharacteristic D₂.surface.carrier = -1)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) :
    ∃ c : F, A.totalMap E = c • A.dotMap F₀ x := by
  obtain ⟨hc, hfin, hχ⟩ := cone_euler K hr hr1
  have hF₀ : eulerCharacteristic F₀.surface.carrier = -1 := by
    rw [eulerCharacteristic_eq_sub_one_of_isDottedOn hF (hCc ▸ hc) (hCc ▸ hfin), hCc, hχ]
    rfl
  set p := D.surface.degree 2 fun e : Empty => e.elim
  have hmap : A.totalMap E =
      A.dotMap F₀ (A.evaluate D (fun e : Empty => e.elim) fun e => e.elim) := by
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
    rw [totalMap_of, dotMap_of]
    exact (A.of_evaluate_eq_of_insertion_outer D F₀ E hins (fun _ => d) fun _ => v).trans
      (congrArg (fun w => DirectSum.of (fun q => A.space K q) _
        (A.evaluate F₀ (fun b : Option Unit => b.elim p fun _ => d) w))
        (funext fun b => by rcases b with _ | ⟨⟩ <;> rfl))
  by_cases hp : p = (0, 1)
  · rw [hmap]
    exact hA.exists_dotMap_eq_smul F₀ hx (hp.trans (by norm_num)) _
  refine ⟨0, ?_⟩
  rw [zero_smul]
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.zero_apply]
  have hne : (D₂.surface.degree 2 fun _ : Unit => D₁.surface.degree 2 fun _ : Unit => d) ≠
      F₀.surface.degree 2 fun b : Option Unit => b.elim p fun _ => d := fun e => hp (by
    simp only [Surface.degree, h₁, h₂, hF₀, Fintype.sum_option, Fintype.sum_unique,
      Option.elim] at e
    simp [Prod.ext_iff] at e ⊢
    omega)
  have e := LinearMap.congr_fun hcomp (DirectSum.of (fun q => A.space K q) d v)
  rw [LinearMap.comp_apply, hmap, dotMap_of, totalMap_of, totalMap_of] at e
  rw [hmap, dotMap_of]
  have h0 := DFunLike.congr_fun e (F₀.surface.degree 2 fun b : Option Unit => b.elim p fun _ => d)
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne.symm] at h0
  rw [h0, map_zero]

end Theory

end Lasagna

end
