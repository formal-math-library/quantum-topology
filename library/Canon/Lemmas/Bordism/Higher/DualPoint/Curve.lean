import Canon.Lemmas.Bordism.Higher.DualPoint.Stretch
import Canon.Lemmas.Bordism.Higher.IntGap
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Change
import Canon.Lemmas.CobordismGeneral.Rotation.LevelFamily

/-!
# Tuples of framed bordisms from curves in the plane

A curve `y = φ x + 1 / 2` in the plane that avoids given intervals of the first coordinate consists
of the pieces in the gaps between them. Each piece, multiplied by a cube, is a framed bordism, cut
along the second coordinate and along the coordinates of the cube. The first coordinate becomes one
of `ℝ^∞`, squeezed into a bounded interval by the arctangent. So the pieces form a tuple of disjoint
framed bordisms, as the levels of the delooping of framed bordisms ask for.

## Main definitions

* `HigherBord.DualPoint.IsCurve`: the conditions on the curve and the intervals.
* `HigherBord.DualPoint.curveGraph`: the graph of the framed bordism in one gap.
* `HigherBord.DualPoint.curveTuple`: the tuple of all pieces.

## Main results

* `HigherBord.DualPoint.IsCurve.exists_strSimplex`: the pieces are framed bordisms.
* `HigherBord.DualPoint.IsCurve.curveGraph_reindex`: selecting intervals joins pieces.
-/

open Set Real Bundle AdditionalLemmas.PBordSegal CobordismGeneral.Rotation
open scoped ContDiff

noncomputable section

namespace HigherBord.DualPoint

variable {a a' l n : ℕ} {k k' : Fin (n + 1) → ℕ}

/-- A smooth family of functions `φ s` on the line, with intervals `A` on the line and intervals `J`
in the directions of a bordism. Within the first interval of `J` the curve `y = φ s x + 1 / 2` does
not meet the intervals of `A`, and over the cuts of the first direction it is not horizontal. -/
structure IsCurve (A : IntSimplex a l) (J : ∀ i : Fin (n + 1), IntSimplex (k i) l)
    (φ : ExtSimplex l → ℝ → ℝ) : Prop where
  smooth : ∃ Φ : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ s x, Φ (s.1, x) = φ s x
  cut : ∀ s x, x ∈ Ioo (A.a 0 s) (A.b (Fin.last a) s) →
    φ s x + 1 / 2 ∈ Ioo ((J 0).a 0 s) ((J 0).b (Fin.last _) s) →
      x ∉ cuts A s ∧ (φ s x + 1 / 2 ∈ cuts (J 0) s → deriv (φ s) x ≠ 0)

/-- The graph of the framed bordism given by the piece of a curve in the gap `c` and the sign `ε`.
A point of it has the arctangent of a number `x` of the gap as its coordinate in `ℝ^∞` and
`φ x + 1 / 2` as its first box coordinate, and its other box coordinates are free. The first
component of the framing is the component of a tangent vector in `ℝ^∞` times the sign, the others
are the other box components. -/
def curveGraph (ε : ℤˣ) (A : IntSimplex a l) (J : ∀ i : Fin (n + 1), IntSimplex (k i) l)
    (φ : ExtSimplex l → ℝ → ℝ) (c : Fin a) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :=
  {z | z.1.1.2 ∈ boxFamily J ∧ ∃ x u : ℝ, A.InGap c z.1.1.2.2 x ∧
    z.1.1.1 = extendZero 1 (fun _ => arctan x) ∧ z.1.1.2.1 0 = φ z.1.1.2.2 x + 1 / 2 ∧
    z.1.2.1 = extendZero 1 (fun _ => u) ∧
    z.1.2.2 0 = deriv (φ z.1.1.2.2) x * ((1 + x ^ 2) * u) ∧
    z.2 = ⟨PUnit.unit, WithLp.toLp 2 (Function.update z.1.2.2 0 (((ε : ℤ) : ℝ) * u))⟩}

variable {A : IntSimplex a l} {J : ∀ i : Fin (n + 1), IntSimplex (k i) l}
  {φ : ExtSimplex l → ℝ → ℝ}

/-- The piece of a curve in a gap is a framed bordism. -/
theorem IsCurve.exists_strSimplex (h : IsCurve A J φ) (ε : ℤˣ) (c : Fin a) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1) k l,
      σ.I = J ∧ σ.graphInf = curveGraph ε A J φ c := by
  obtain ⟨⟨Φ, hΦ, hφ⟩, hcut⟩ := h
  obtain ⟨a₀, ha₀, ea₀⟩ := A.smooth_a c.castSucc
  obtain ⟨b₀, hb₀, eb₀⟩ := A.smooth_b c.castSucc
  obtain ⟨a₁, ha₁, ea₁⟩ := A.smooth_a c.succ
  obtain ⟨b₁, hb₁, eb₁⟩ := A.smooth_b c.succ
  have hc : c.castSucc ≤ c.succ := Fin.castSucc_lt_succ.le
  obtain ⟨κ, hκ, hκ'⟩ := exists_stretch (S := {y : Fin (l + 1) → ℝ | ∑ i, y i = 1})
    (isClosed_eq (by fun_prop) continuous_const) ha₀.continuous hb₀.continuous ha₁.continuous
    hb₁.continuous (fun s hs => by rw [ea₀ ⟨s, hs⟩, eb₀ ⟨s, hs⟩]; exact A.lt _ _)
    (fun s hs => by rw [ea₁ ⟨s, hs⟩, eb₁ ⟨s, hs⟩]; exact A.lt _ _)
    (fun s hs => by rw [ea₀ ⟨s, hs⟩, ea₁ ⟨s, hs⟩]; exact A.a_mono _ _ hc _)
    (fun s hs => by rw [eb₀ ⟨s, hs⟩, eb₁ ⟨s, hs⟩]; exact A.b_mono _ _ hc _)
  replace hκ' := fun v (s : ExtSimplex l) => hκ' v s.1 s.2
  simp only [ea₀, eb₀, ea₁, eb₁] at hκ'
  let G : Ambient 1 (n + 1) l → ℝ := fun e => e.2.1 0 - Φ (e.2.2, κ (e.1 0, e.2.2)) - 1 / 2
  have hG : ContDiff ℝ ∞ G := by
    fun_prop
  have hG' : ∀ x : Total 1 (n + 1) l,
      G x.toAmbient = x.2.1 0 - φ x.2.2 (κ (x.1 0, x.2.2.1)) - 1 / 2 := fun x => by
    rw [← hφ]
    rfl
  have zero : ∀ x : Total 1 (n + 1) l, x.2 ∈ boxFamily J → (G x.toAmbient = 0 ↔
      ∃ y, A.InGap c x.2.2 y ∧ x.1 = (fun _ => arctan y) ∧ x.2.1 0 = φ x.2.2 y + 1 / 2) := by
    intro x hx
    obtain ⟨h₁, h₂, h₃⟩ := hκ' (x.1 0) x.2.2
    rw [hG']
    constructor
    · intro h
      set y := κ (x.1 0, x.2.2.1)
      have hy : x.2.1 0 = φ x.2.2 y + 1 / 2 := by linarith
      have avoid : ∀ j, ¬(A.a j x.2.2 < y ∧ y < A.b j x.2.2) := fun j hj =>
        (hcut x.2.2 y ⟨(A.a_mono _ _ (Fin.zero_le _) _).trans_lt hj.1,
          hj.2.trans_le (A.b_mono _ _ (Fin.le_last _) _)⟩ (hy ▸ hx 0)).1
            (mem_iUnion.2 ⟨j, hj.1.le, hj.2.le⟩)
      have h₄ := not_lt.1 fun h => avoid _ (h₁ h)
      have h₅ := not_lt.1 fun h => avoid _ (h₂ h)
      have hv : x.1 0 = arctan y := by
        rw [h₃ h₄ h₅, arctan_tan ((neg_pi_div_two_lt_arctan _).trans_le h₄)
          (h₅.trans_lt (arctan_lt_pi_div_two _))]
      rw [hv] at h₄ h₅
      replace h₄ := arctan_strictMono.le_iff_le.1 h₄
      replace h₅ := arctan_strictMono.le_iff_le.1 h₅
      have hmem := (hcut x.2.2 y ⟨((A.a_mono _ _ (Fin.zero_le _) _).trans_lt
        (A.lt c.castSucc _)).trans_le h₄, h₅.trans_lt ((A.lt c.succ _).trans_le
          (A.b_mono _ _ (Fin.le_last _) _))⟩ (hy ▸ hx 0)).1
      exact ⟨y, ⟨lt_of_le_of_ne h₄ fun e => hmem (mem_iUnion.2 ⟨_, e ▸ (A.lt _ _).le, e.ge⟩),
        lt_of_le_of_ne h₅ fun e => hmem (mem_iUnion.2 ⟨_, e.ge, e ▸ (A.lt _ _).le⟩)⟩,
        funext fun i => Fin.fin_one_eq_zero i ▸ hv, hy⟩
    · rintro ⟨y, hy, h₄, h₅⟩
      have h₆ := congrFun h₄ 0
      rw [h₃ (h₆ ▸ (arctan_strictMono hy.1).le) (h₆ ▸ (arctan_strictMono hy.2).le), h₆,
        tan_arctan, h₅]
      ring
  have tangent : ∀ (x : Total 1 (n + 1) l) y, A.InGap c x.2.2 y → x.1 = (fun _ => arctan y) →
      ∀ u, fibreForm G x u = u.2 0 - deriv (φ x.2.2) y * ((1 + y ^ 2) * u.1 0) := by
    intro x y hy hx u
    have h₁ := (hG.differentiable (by simp) x.toAmbient).hasFDerivAt.hasLineDerivAt
      (u.1, u.2, (0 : Fin (l + 1) → ℝ))
    refine h₁.unique (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => x.2.1 0 + t * u.2 0 -
      φ x.2.2 (tan (arctan y + t * u.1 0)) - 1 / 2) ?_ ?_)
    · have h₂ : HasDerivAt (φ x.2.2) (deriv (φ x.2.2) y) (tan (arctan y + 0 * u.1 0)) := by
        rw [zero_mul, add_zero, tan_arctan, ← funext (hφ x.2.2)]
        exact ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
      have h₃ : HasDerivAt tan (1 + y ^ 2) (arctan y + 0 * u.1 0) := by
        have := hasDerivAt_tan (cos_arctan_pos y).ne'
        rwa [cos_sq_arctan, one_div_one_div, ← add_zero (arctan y), ← zero_mul (u.1 0)] at this
      have h₄ : ∀ b w : ℝ, HasDerivAt (fun t : ℝ => b + t * w) w 0 := fun b w => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add b
      refine (((h₄ _ _).sub (h₂.comp 0 (h₃.comp 0 (h₄ _ _)))).sub_const _)
    · have hc : ContinuousAt (fun t : ℝ => arctan y + t * u.1 0) 0 := by fun_prop
      have h₂ := hc.eventually_mem (s := Ioo (arctan (A.b c.castSucc x.2.2))
        (arctan (A.a c.succ x.2.2))) (isOpen_Ioo.mem_nhds (by
          simpa using ⟨hy.1, hy.2⟩))
      filter_upwards [h₂] with t ht
      have h₃ := hG' (x.1 + t • u.1, x.2.1 + t • u.2, x.2.2)
      have h₄ : x.1 0 + t * u.1 0 = arctan y + t * u.1 0 := by rw [hx]
      have h₅ : x.toAmbient + t • (u.1, u.2, (0 : Fin (l + 1) → ℝ)) =
          Total.toAmbient (x.1 + t • u.1, x.2.1 + t • u.2, x.2.2) :=
        Prod.ext rfl (Prod.ext rfl (by simp [Total.toAmbient]))
      rw [h₅, h₃]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h₄, (hκ' _ _).2.2 ht.1.le ht.2.le]
  have hL : IsLevelFamily J G := by
    refine ⟨hG, ⟨π / 2, fun x hx => ?_⟩, fun x hx => ?_, fun i j x hx h₁ h₂ => ?_⟩
    · obtain ⟨y, -, h, -⟩ := (zero x hx.2).1 hx.1
      rw [h]
      exact abs_le.2 ⟨(neg_pi_div_two_lt_arctan y).le, (arctan_lt_pi_div_two y).le⟩
    · obtain ⟨y, hy, h, -⟩ := (zero x hx.2).1 hx.1
      exact ⟨(0, Pi.single 0 1), by simp [tangent x y hy h]⟩
    · obtain ⟨y, hy, h, hy'⟩ := (zero x hx.2).1 hx.1
      by_cases hi : i = 0
      · subst hi
        have h₃ := (hcut x.2.2 y ⟨?_, ?_⟩ (hy' ▸ hx.2 0)).2 (hy' ▸ mem_iUnion.2 ⟨j, h₁, h₂⟩)
        refine ⟨(fun _ => 1, 0), ?_, fun _ _ => rfl⟩
        · rw [tangent x y hy h]
          have : 0 < 1 + y ^ 2 := by positivity
          simpa using ⟨h₃, this.ne'⟩
        · exact ((A.a_mono _ _ (Fin.zero_le _) _).trans_lt (A.lt _ _)).trans hy.1
        · exact hy.2.trans ((A.lt _ _).trans_le (A.b_mono _ _ (Fin.le_last _) _))
      · refine ⟨(0, Pi.single 0 1), by simp [tangent x y hy h], fun m hm => ?_⟩
        exact Pi.single_eq_of_ne (fun e : m = 0 => hi (Fin.le_zero_iff.1 (e ▸ hm))) 1
  let L : ((Fin 1 → ℝ) × (Fin (n + 1) → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => WithLp.toLp 2 (Function.update u.2 0 (((ε : ℤ) : ℝ) * u.1 0))
      map_add' := fun u v => by
        rw [← WithLp.toLp_add, ← Function.update_add, ← mul_add]
        rfl
      map_smul' := fun t u => by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, ← Function.update_smul, smul_eq_mul,
          mul_left_comm]
        rfl }
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ε.ne_zero
  refine ⟨hL.framed (fun _ => L) (fun x u hu hu' => ?_)
    (L.continuous_of_finiteDimensional.comp continuous_snd), rfl, Set.ext fun z =>
      (hL.mem_graphInf_framed _ _ _ z).trans ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, h, -⟩ := (zero x.1 x.2.2).1 x.2.1
    have h₁ : Function.update u.2 0 (((ε : ℤ) : ℝ) * u.1 0) = 0 := congrArg WithLp.ofLp hu'
    have h₂ : u.1 0 = 0 := by simpa [hε] using congrFun h₁ 0
    rw [tangent _ y hy h, h₂, mul_zero, mul_zero, sub_zero] at hu
    refine Prod.ext (funext fun i => Fin.fin_one_eq_zero i ▸ h₂) (funext fun i => ?_)
    by_cases hi : i = 0
    · rw [hi, hu]
      rfl
    · simpa [hi] using congrFun h₁ i
  · rintro ⟨x, u, hx, hu, rfl⟩
    obtain ⟨y, hy, h, hy'⟩ := (zero x hx.2).1 hx.1
    rw [tangent _ y hy h, sub_eq_zero] at hu
    exact ⟨hx.2, y, u.1 0, hy, congrArg (extendZero 1) h, hy', congrArg (extendZero 1)
      (funext fun i => congrArg u.1 (Fin.fin_one_eq_zero i)), hu, rfl⟩
  · rintro ⟨hz, y, u, hy, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨(fun _ => arctan y, z.1.1.2), (fun _ => u, z.1.2.2), ⟨(zero _ hz).2 ⟨y, hy, rfl, h₂⟩,
      hz⟩, ?_, ?_⟩
    · rw [tangent _ y hy rfl, h₄, sub_self]
    · exact Prod.ext (Prod.ext (Prod.ext h₁ rfl) (Prod.ext h₃ rfl)) h₅

/-- A number lies in one gap at most. -/
theorem inGap_unique {c c' : Fin a} {s : ExtSimplex l} {t : ℝ} (h : A.InGap c s t)
    (h' : A.InGap c' s t) : c = c' := by
  have key : ∀ {c c' : Fin a}, A.InGap c s t → A.InGap c' s t → ¬c < c' := fun {c c'} h h' hlt =>
    (((h.2.trans_le (A.a_mono _ _ (Fin.succ_le_castSucc_iff.2 hlt) s)).trans (A.lt _ s)).trans
      h'.1).false
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- The framed bordisms given by the pieces of a curve, as a tuple indexed by the gaps. -/
def curveTuple (ε : ℤˣ) (h : IsCurve A J φ) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) a k l :=
  ⟨(J, curveGraph ε A J φ), ⟨1, h.exists_strSimplex ε⟩, fun c c' hne => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, ⟨-, x, -, hx, h₁, -⟩, rfl⟩ ⟨z', ⟨-, x', -, hx', h₁', -⟩, hz⟩
    have h₂ : z'.1.1 = z.1.1 := hz
    rw [h₂] at h₁' hx'
    have h₃ := arctan_injective (congrFun (extendZero_injective 1 (h₁.symm.trans h₁')) 0)
    exact hne (inGap_unique hx (h₃ ▸ hx'))⟩

/-- Selecting intervals joins the pieces in the gaps that are joined, and cuts them down. -/
theorem IsCurve.curveGraph_reindex (h : IsCurve A J φ) (ε : ℤˣ)
    (f : Fin (a' + 1) →o Fin (a + 1)) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (c' : Fin a') :
    curveGraph ε (A.reindex f) (fun i => (J i).reindex (g i)) φ c' =
      (⋃ c : Fin a, ⋃ (_ : HigherCat.cutIndex f c.succ = c'.succ), curveGraph ε A J φ c) ∩
        {z | z.1.1.2 ∈ boxFamily fun i => (J i).reindex (g i)} := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, x, u, hx, h₁, h₂, h₃⟩
    have hz' := boxFamily_reindex_subset J g hz
    have hx₁ : A.a 0 z.1.1.2.2 < x := ((A.a_mono _ _ (Fin.zero_le _) _).trans_lt
      (A.lt _ _)).trans hx.1
    have hx₂ : x < A.b (Fin.last a) z.1.1.2.2 := hx.2.trans
      ((A.lt _ _).trans_le (A.b_mono _ _ (Fin.le_last _) _))
    obtain ⟨c, hc, -⟩ := A.existsUnique_inGap hx₁ hx₂ fun j hj =>
      (h.cut _ x ⟨hx₁, hx₂⟩ (h₂ ▸ hz' 0)).1 (mem_iUnion.2 ⟨j, hj⟩)
    exact ⟨⟨c, (A.inGap_reindex_iff f hc c').1 hx, hz', x, u, hc, h₁, h₂, h₃⟩, hz⟩
  · rintro ⟨⟨c, hc, -, x, u, hx, h₁⟩, hz⟩
    exact ⟨hz, x, u, (A.inGap_reindex_iff f hx c').2 hc, h₁⟩

/-- Selecting intervals keeps the conditions. -/
theorem IsCurve.reindex (h : IsCurve A J φ) (f : Fin (a' + 1) →o Fin (a + 1))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsCurve (A.reindex f) (fun i => (J i).reindex (g i)) φ where
  smooth := h.smooth
  cut s x hx hy := by
    have h₁ := h.cut s x ⟨(A.a_mono _ _ (Fin.zero_le _) s).trans_lt hx.1,
      hx.2.trans_le (A.b_mono _ _ (Fin.le_last _) s)⟩ ⟨((J 0).a_mono _ _ (Fin.zero_le _) s).trans_lt
        hy.1, hy.2.trans_le ((J 0).b_mono _ _ (Fin.le_last _) s)⟩
    exact ⟨fun h => h₁.1 (iUnion_subset (fun j => subset_iUnion_of_subset (f j) subset_rfl) h),
      fun h => h₁.2 (iUnion_subset (fun j => subset_iUnion_of_subset (g 0 j) subset_rfl) h)⟩

/-- Selecting intervals in the other directions. -/
theorem curveTuple_reindex (ε : ℤˣ) (h : IsCurve A J φ)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (curveTuple ε h).reindex g = curveTuple ε (h.reindex OrderHom.id g) := by
  refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
  refine Eq.trans ?_ (h.curveGraph_reindex ε OrderHom.id g c).symm
  simp only [HigherCat.cutIndex_id, Fin.succ_inj, iUnion_iUnion_eq_left]
  rfl

end HigherBord.DualPoint
