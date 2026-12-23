/-
Ends of a ribbon graph at marked points, read on the faces of the cube.
-/
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Ends
import Canon.Bridge.Proofs.Skein.Ribbon.CubeReading

/-!
# Ends of a ribbon graph read on the faces of the cube

Let a 3-manifold be read in space so that a collar of a part of its boundary becomes, over the
marked points of this part, a product with a face of the cube.  Then the ends of a ribbon graph at
the marked points are read as vertical ends at points of the face, with the framings of the marked
points.

## Main definitions

* `DGGPR.IsFaceEnd c f O top s a p`: the product over the marked point `p`.
* `DGGPR.IsFace c f O top s A P`: the products over all marked points.

## Main results

* `DGGPR.exists_isFace`: the points of the face.
* `DGGPR.IsFaceEnd.exists_isProductEnd`: the product, from the cube to the collar.
* `DGGPR.IsFaceEnd.exists_isCubeEnd`: the end of the graph at a point of the face.
-/

universe v u

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)
open RibbonGraphB (level spaceOrientation openSquare)

noncomputable section

open Module in
open RibbonGraphB in
/-- Positive frames of space are those with positive determinant. -/
theorem Clasper.isPositiveFrame_space_iff {p a b c : ℝ × ℝ × ℝ} :
    Clasper.IsPositiveFrame (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) p
      ![a, b, c] ↔ 0 < det3 a b c := by
  let e : Basis (Fin (finrank ℝ (ℝ × ℝ × ℝ))) ℝ (ℝ × ℝ × ℝ) :=
    (Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)
  have hdet : ∀ v : Fin (finrank ℝ (ℝ × ℝ × ℝ)) → ℝ × ℝ × ℝ,
      (∀ i, v i = ![a, b, c] (Fin.cast finrank_space i)) → e.det v = det3 a b c := fun v hv => by
    rw [Basis.det_reindex, det_spaceBasis]
    simp only [Function.comp_apply, hv]
    rfl
  constructor
  · rintro ⟨h, f, hf, hfo⟩
    rw [← hdet f hf]
    exact (e.orientation_eq_iff_det_pos f).1 hfo.symm
  · intro h
    let v : Fin (finrank ℝ (ℝ × ℝ × ℝ)) → ℝ × ℝ × ℝ := fun i =>
      ![a, b, c] (Fin.cast finrank_space i)
    have hv : 0 < e.det v := (hdet v fun _ => rfl).symm ▸ h
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e).2 hv.ne'.isUnit
    let f : Basis (Fin (finrank ℝ (ℝ × ℝ × ℝ))) ℝ (ℝ × ℝ × ℝ) := Basis.mk hli hsp.ge
    have hf : ⇑f = v := Basis.coe_mk hli hsp.ge
    exact ⟨finrank_space, f, congrFun hf, ((e.orientation_eq_iff_det_pos f).2 (hf ▸ hv)).symm⟩

namespace DGGPR

open Canon (EmbeddedRibbonGraph CouponColour)
open Canon.EmbeddedRibbonGraph (readVec IsCubeEnd)

variable {C : Type u} {X : Type*} {F : ClosedOrientedManifold 2}

/-- Near the point `a` of the bottom or top face of the cube the reading `f` is a product with the
collar `c` of a surface over the marked point `p`, with slope `s`. -/
structure IsFaceEnd (c : F.carrier → ℝ → X) (f : X → ℝ × ℝ × ℝ) (O : Set X) (top : Bool) (s : ℝ)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (p : MarkedPoint C F) : Prop where
  colour_eq : a.2.2.1 = p.colour
  positive_eq : a.2.2.2 = p.positive
  exists_product : ∃ (g : ℝ × ℝ → F.carrier) (U : Set (ℝ × ℝ)) (d : ℝ), IsOpen U ∧ a.1 ∈ U ∧
    0 < d ∧ s * d < 1 ∧ g a.1 = p.pt ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1 = p.vec ∧ ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
      c (g q) u ∈ O ∧ f (c (g q) u) = (q.1, q.2, if top then 1 - s * u else s * u)

/-- The points `A` of a face of the cube are those over the marked points `P`. -/
structure IsFace (c : F.carrier → ℝ → X) (f : X → ℝ × ℝ × ℝ) (O : Set X) (top : Bool) (s : ℝ)
    (A : RibbonGraphB.Boundary C) (P : Set (MarkedPoint C F)) : Prop where
  exists_mark : ∀ a ∈ A.pts, ∃ p ∈ P, IsFaceEnd c f O top s a p
  exists_point : ∀ p ∈ P, ∃ a ∈ A.pts, IsFaceEnd c f O top s a p

variable {c : F.carrier → ℝ → X} {f : X → ℝ × ℝ × ℝ} {O : Set X} {top : Bool} {s : ℝ}
  {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}

/-- The points of a face over the marked points. -/
theorem exists_isFace {n : ℕ} (m : Fin n → MarkedPoint C F) {b : Fin n → ℝ × ℝ}
    (hb : Function.Injective b) (hb' : ∀ j, b j ∈ openSquare)
    (h : ∀ j, ∃ (g : ℝ × ℝ → F.carrier) (U : Set (ℝ × ℝ)) (d : ℝ), IsOpen U ∧ b j ∈ U ∧ 0 < d ∧
      s * d < 1 ∧ g (b j) = (m j).pt ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (b j) ∧
      Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (b j)) ∧ ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
        c (g q) u ∈ O ∧ f (c (g q) u) = (q.1, q.2, if top then 1 - s * u else s * u)) :
    ∃ A : RibbonGraphB.Boundary C, IsFace c f O top s A (range m) := by
  choose g U d hU hbU hd hsd hgb hgd hgs hprod using h
  choose v hv using fun j => hgs j (m j).vec
  have key : ∀ j, IsFaceEnd c f O top s (b j, v j, (m j).colour, (m j).positive) (m j) := fun j =>
    ⟨rfl, rfl, g j, U j, d j, hU j, hbU j, hd j, hsd j, hgb j, hgd j, hv j, hprod j⟩
  refine ⟨{ pts := range fun j => (b j, v j, (m j).colour, (m j).positive)
            finite := finite_range _
            mem_openSquare := ?_
            framing_ne_zero := ?_
            position_injective := ?_ }, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hb' j
  · rintro _ ⟨j, rfl⟩ h0
    exact (m j).vec_ne_zero ((hv j).symm.trans ((congrArg _ h0).trans (map_zero _)))
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ e
    obtain rfl : j = k := hb e
    rfl
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, mem_range_self j, key j⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, mem_range_self j, key j⟩

/-- A reading that is a product near a face is undone by a product with the collar. -/
theorem IsFaceEnd.exists_isProductEnd {Y : Type*} (h : IsFaceEnd c f O top s a p) (hs : 0 < s)
    {N : Set (ℝ × ℝ × ℝ)} {inv : N.Nonempty → ℝ × ℝ × ℝ → X} {Φ : X → Y}
    {b : EuclideanHalfSpace 1 × F.carrier → Y} {ε : ℝ} (hε : 0 < ε)
    (hN : ∀ y, ∀ u ∈ Ioo (0 : ℝ) ε, c y u ∈ O →
      f (c y u) ∈ N ∧ ∀ h, inv h (f (c y u)) = c y u)
    (hb : ∀ y, ∀ u < ε, Φ (c y u) = b (Manifold.halfLineMk u, y)) :
    ∃ h, IsProductEnd b N (Φ ∘ inv h) top a p := by
  obtain ⟨g, U, d, hU, haU, hd, hsd, hga, -, hgv, hprod⟩ := h.exists_product
  have key : ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) (min d ε),
      (q.1, q.2, if top then 1 - s * u else s * u) ∈ N ∧
        ∀ h, inv h (q.1, q.2, if top then 1 - s * u else s * u) = c (g q) u := fun q hq u hu => by
    obtain ⟨h1, h2⟩ := hprod q hq u ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩
    rw [← h2]
    exact hN _ u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩ h1
  have hm : 0 < min d ε := lt_min hd hε
  refine ⟨⟨_, (key a.1 haU _ ⟨half_pos hm, half_lt_self hm⟩).1⟩, h.colour_eq, h.positive_eq, g,
    fun u => if top then 1 - s * u else s * u, U, min d ε, hU, haU, hm, ?_, fun u hu => ?_, ?_, hga,
    hgv, fun q hq u hu => ?_⟩
  · cases top <;> simp <;> fun_prop
  · have h1 : 0 < s * u := mul_pos hs hu.1
    have h2 : s * u < 1 := (mul_lt_mul_of_pos_left (hu.2.trans_le (min_le_left _ _)) hs).trans hsd
    cases top <;> simp <;> constructor <;> linarith
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    cases top
    · exact Continuous.tendsto' (by simp; fun_prop) 0 _ (by simp [level])
    · exact Continuous.tendsto' (by simp; fun_prop) 0 _ (by simp [level])
  · obtain ⟨h1, h2⟩ := key q hq u hu
    exact ⟨h1, (congrArg Φ (h2 _)).trans (hb _ u (hu.2.trans_le (min_le_right _ _)))⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) X}
  {c : F.carrier → ℝ → X} {f : X → ℝ × ℝ × ℝ} {O : Set X}

/-- The end of a ribbon graph at a marked point is read as the end at the point of the face. -/
theorem IsFaceEnd.exists_isCubeEnd (h : IsFaceEnd c f O top s a p)
    (hf : ∀ x ∈ O, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f x)
    (ho : ∀ x ∈ O,
      o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f x)
    {φ : F.carrier → X} (hφ : MDifferentiable (𝓡 2) (𝓡∂ (2 + 1)) φ) (hc : ∀ y, c y 0 = φ y)
    {P : Set (MarkedPoint C F)} (hG : EndsAt o G φ top P) (hp : p ∈ P)
    (hline : ∀ i (k : Fin 2), G.curve (Sum.inr i) ((k : ℕ) : ℝ) = φ p.pt → ∀ d > 0,
      ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ∃ u ∈ Ico (0 : ℝ) d, G.curve (Sum.inr i) t = c p.pt u) :
    ∃ i k j, G.endpoint (i, k) = Sum.inr j ∧ G.curve (Sum.inr i) ((k : ℕ) : ℝ) = φ p.pt ∧
      IsCubeEnd f G i k top a := by
  obtain ⟨i, k, j, hj, hcol, hup, hpt, w, hw, hframe⟩ := hG.exists_end p hp
  obtain ⟨g, U, d, hU, haU, hd, hsd, hga, hgd, hgv, hprod⟩ := h.exists_product
  have hflat : ∀ q ∈ U, φ (g q) ∈ O ∧ f (φ (g q)) = (q.1, q.2, level top) := fun q hq => by
    have h0 := hprod q hq 0 ⟨le_rfl, hd⟩
    rw [hc] at h0
    refine ⟨h0.1, h0.2.trans ?_⟩
    cases top <;> simp [level]
  have hvec : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f (φ p.pt)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) φ p.pt p.vec) = (a.2.1.1, a.2.1.2, 0) := by
    have h1 : ∀ y, g a.1 = y → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q => f (φ (g q))) a.1
        ((mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f (φ y)).comp
          ((mfderiv (𝓡 2) (𝓡∂ (2 + 1)) φ y).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1))) := by
      rintro _ rfl
      exact (hf _ (hflat _ haU).1).hasMFDerivAt.comp a.1
        ((hφ _).hasMFDerivAt.comp a.1 hgd.hasMFDerivAt)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, level top) : ℝ × ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a.1 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (level top) a.1))
    have h3 := (h1 _ hga).congr_of_eventuallyEq
      (f₁ := fun q : ℝ × ℝ => ((q.1, q.2, level top) : ℝ × ℝ × ℝ))
      (eventually_of_mem (hU.mem_nhds haU) fun q hq => (hflat q hq).2.symm)
    rw [← hgv]
    exact (DFunLike.congr_fun
      (hasMFDerivAt_unique (hasMFDerivAt_iff_hasFDerivAt.2 h2) h3) a.2.1).symm
  refine ⟨i, k, j, hj, hpt, hcol.trans h.colour_eq.symm, h.positive_eq.trans hup, ?_, ?_, ?_⟩
  · rw [hpt, ← hga, (hflat _ haU).2]
  · filter_upwards [hline i k hpt d hd] with t ⟨u, hu, e⟩
    rw [e, ← hga, (hprod _ haU u hu).2]
    exact ⟨rfl, rfl⟩
  · have hO : φ p.pt ∈ O := hga ▸ (hflat _ haU).1
    have hr : ∀ v, readVec f (𝓡∂ (2 + 1)) (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) v =
        readVec f (𝓡∂ (2 + 1)) (φ p.pt) v := fun v =>
      congrArg (fun x => readVec f (𝓡∂ (2 + 1)) x v) hpt
    refine (Clasper.isPositiveFrame_space_iff (p := f (φ p.pt))).1 (Eq.subst
      (motive := fun v : Fin 3 → ℝ × ℝ × ℝ => Clasper.IsPositiveFrame _ _ v) (funext fun l => ?_)
      (hframe.map_of_preservesAt (ho _ hO)))
    fin_cases l
    exacts [(hr _).symm, (congrArg _ hw.symm).trans (hr _).symm, hvec]

end DGGPR

end
