import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.Reparametrize

/-!
# Changes of coordinates in families of embedded bordisms

A family of bordisms embedded in `ℝ^r × ℝ^d` is pulled back along a map of the box coordinates and
the simplex: every box coordinate changes on its own, smoothly in the parameters, and the point of
the simplex may depend on one of the box coordinates. The result is a family again if the
coordinates move wherever the family is not cut.

## Main definitions

* `AdditionalLemmas.PBordSegal.cuts I s`: the union of the intervals of `I` at `s`.
* `AdditionalLemmas.PBordSegal.IsChange`: the changes of coordinates.
* `AdditionalLemmas.PBordSegal.change`: the pullback of a family along a change of coordinates.
-/

open Set
open scoped ContDiff

namespace AdditionalLemmas.PBordSegal

open HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The union of the intervals `I_0, …, I_k` at the parameter `s`. -/
def cuts {k : ℕ} (I : IntSimplex k l) (s : ExtSimplex l) : Set ℝ :=
  ⋃ c, Icc (I.a c s) (I.b c s)

/-- A function of a height and a point of the extended simplex is smooth if it is the restriction
of a smooth function of the ambient space. -/
def IsSmoothTrack {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → ExtSimplex m → F) :
    Prop :=
  ∃ G : ℝ × (Fin (m + 1) → ℝ) → F, ContDiff ℝ ∞ G ∧ ∀ x s, G (x, s.1) = f x s

/-- The map of box coordinates and simplices that `φ` and `γ` give. The point of the simplex depends
on the `i`-th box coordinate. -/
def changeMap (i : Fin d) (φ : Fin d → ℝ → ExtSimplex m → ℝ) (γ : ℝ → ExtSimplex m → ExtSimplex l)
    (q : (Fin d → ℝ) × ExtSimplex m) : (Fin d → ℝ) × ExtSimplex l :=
  (fun j => φ j (q.1 j) q.2, γ (q.1 i) q.2)

/-- A change of coordinates from the intervals `I` to the intervals `K`. It is smooth, keeps the
boxes and the cuts, and every coordinate moves where it is not cut; the point of the simplex moves
only where the `i`-th coordinate is cut. -/
structure IsChange (i : Fin d) (I : ∀ j, IntSimplex (k j) l) (K : ∀ j, IntSimplex (k' j) m)
    (φ : Fin d → ℝ → ExtSimplex m → ℝ) (γ : ℝ → ExtSimplex m → ExtSimplex l) : Prop where
  smooth_φ : ∀ j, IsSmoothTrack (φ j)
  smooth_γ : IsSmoothTrack fun x s => (γ x s).1
  box : ∀ q ∈ boxFamily K, changeMap i φ γ q ∈ boxFamily I
  cut : ∀ q ∈ boxFamily K, ∀ j, q.1 j ∈ cuts (K j) q.2 →
    φ j (q.1 j) q.2 ∈ cuts (I j) (γ (q.1 i) q.2)
  rise : ∀ q ∈ boxFamily K, ∀ j, deriv (φ j · q.2) (q.1 j) = 0 →
    φ j (q.1 j) q.2 ∈ cuts (I j) (γ (q.1 i) q.2)
  rest : ∀ q ∈ boxFamily K, φ i (q.1 i) q.2 ∉ cuts (I i) (γ (q.1 i) q.2) →
    deriv (fun x => (γ x q.2).1) (q.1 i) = 0

/-- A change of coordinates is continuous. -/
theorem IsChange.continuous {i : Fin d} {I : ∀ j, IntSimplex (k j) l}
    {K : ∀ j, IntSimplex (k' j) m} {φ : Fin d → ℝ → ExtSimplex m → ℝ}
    {γ : ℝ → ExtSimplex m → ExtSimplex l} (h : IsChange i I K φ γ) :
    Continuous (changeMap i φ γ) := by
  have hc : ∀ j, Continuous fun q : (Fin d → ℝ) × ExtSimplex m => (q.1 j, q.2.1) := fun j => by
    fun_prop
  obtain ⟨g, hg, hgγ⟩ := h.smooth_γ
  refine (continuous_pi fun j => ?_).prodMk (continuous_induced_rng.2 ?_)
  · obtain ⟨f, hf, hfφ⟩ := h.smooth_φ j
    exact (hf.continuous.comp (hc j)).congr fun q => hfφ _ _
  · exact (hg.continuous.comp (hc i)).congr fun q => hgγ _ _

/-- Near each of its points a family of bordisms has an equation whose kernel reaches all directions
of the simplex, together with all values of the box coordinates from a cut one on. -/
theorem exists_equation (σ : PBordSimplex r n d k l) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ (c : ℕ) (F : Ambient r d l → Fin c → ℝ), c + (n + l) = Module.finrank ℝ (Ambient r d l) ∧
      IsLocalEquation (Total.toAmbient '' σ.M) x.toAmbient F ∧
      (∀ e, fderiv ℝ F x.toAmbient e = 0 → ∑ j, e.2.2 j = 0) ∧
      ∀ (t : Fin d → ℝ) (v : Fin (l + 1) → ℝ), ∑ j, v j = 0 → ∃ e, fderiv ℝ F x.toAmbient e = 0 ∧
        e.2.2 = v ∧ ∀ j j', j' ≤ j → x.2.1 j' ∈ cuts (σ.I j') x.2.2 → e.2.1 j = t j := by
  by_cases h : {j | x.2.1 j ∈ cuts (σ.I j) x.2.2}.Nonempty
  · obtain ⟨j₀, h₀, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) _ h
    obtain ⟨c, hc⟩ := mem_iUnion.1 h₀
    obtain ⟨-, c, F, hF, hF', h₁, h₂⟩ := σ.cut_submersive j₀ c x hx hc.1 hc.2
    refine ⟨c, F, hF, hF', fun e he => (mem_simplexDirection _).1 (h₁ e he).2, fun t v hv => ?_⟩
    obtain ⟨e, he, he'⟩ := h₂ (fun j => t j.1, v) ⟨trivial, (mem_simplexDirection _).2 hv⟩
    exact ⟨e, he, congrArg Prod.snd he', fun j j' hj hj' =>
      congrFun (congrArg Prod.fst he') ⟨j, (not_lt.1 (hmin j' hj')).trans hj⟩⟩
  · obtain ⟨-, c, F, hF, hF', h₁, h₂⟩ := σ.submersion x hx
    refine ⟨c, F, hF, hF', fun e he => (mem_simplexDirection _).1 (h₁ e he), fun t v hv => ?_⟩
    obtain ⟨e, he, he'⟩ := h₂ v ((mem_simplexDirection _).2 hv)
    exact ⟨e, he, he', fun j j' _ hj' => (h ⟨j', hj'⟩).elim⟩

section Ambient

variable (i : Fin d) (f : Fin d → ℝ × (Fin (m + 1) → ℝ) → ℝ)
  (g : ℝ × (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)

/-- The map of ambient spaces that changes the box coordinates by `f` and the simplex coordinates by
`g`. It preserves the sum of the simplex coordinates. -/
def ambientChange (r : ℕ) (e : Ambient r d m) : Ambient r d l :=
  (e.1, fun j => f j (e.2.1 j, e.2.2), g (e.2.1 i, e.2.2) +
    (∑ j, e.2.2 j - ∑ j, g (e.2.1 i, e.2.2) j) • (Pi.single 0 1 : Fin (l + 1) → ℝ))

variable {i f g}

/-- The map of ambient spaces preserves the sum of the simplex coordinates. -/
theorem sum_ambientChange (e : Ambient r d m) :
    ∑ j, (ambientChange i f g r e).2.2 j = ∑ j, e.2.2 j := by
  simp [ambientChange, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The map of ambient spaces is smooth. -/
theorem contDiff_ambientChange (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ambientChange i f g r) := by
  have hc : ∀ j, ContDiff ℝ ∞ fun e : Ambient r d m => (e.2.1 j, e.2.2) := fun j => by fun_prop
  have hg' := hg.comp (hc i)
  have hs : ContDiff ℝ ∞ fun e : Ambient r d m => ∑ j, e.2.2 j := by fun_prop
  exact contDiff_fst.prodMk ((contDiff_pi.2 fun j => (hf j).comp (hc j)).prodMk (hg'.add
    ((hs.sub (.sum fun j _ => contDiff_pi.1 hg' j)).smul contDiff_const)))

/-- The derivative of the map of ambient spaces. -/
theorem fderiv_ambientChange (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hg : ContDiff ℝ ∞ g)
    (e e' : Ambient r d m) : fderiv ℝ (ambientChange i f g r) e e' =
      (e'.1, fun j => fderiv ℝ (f j) (e.2.1 j, e.2.2) (e'.2.1 j, e'.2.2),
        fderiv ℝ g (e.2.1 i, e.2.2) (e'.2.1 i, e'.2.2) +
          (∑ j, e'.2.2 j - ∑ j, fderiv ℝ g (e.2.1 i, e.2.2) (e'.2.1 i, e'.2.2) j) •
            (Pi.single 0 1 : Fin (l + 1) → ℝ)) := by
  let P : Ambient r d m →L[ℝ] Fin (m + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _)
  let C : ∀ j : Fin d, Ambient r d m →L[ℝ] ℝ × (Fin (m + 1) → ℝ) := fun j =>
    ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) _).comp
      (ContinuousLinearMap.snd ℝ _ _))).prod P
  have h1 : ∀ j, HasFDerivAt (fun e => f j (C j e)) _ e := fun j =>
    (((hf j).differentiable (by simp)) (C j e)).hasFDerivAt.comp e (C j).hasFDerivAt
  have h2 : HasFDerivAt (fun e => g (C i e)) _ e :=
    ((hg.differentiable (by simp)) (C i e)).hasFDerivAt.comp e (C i).hasFDerivAt
  have h3 : HasFDerivAt (fun e : Ambient r d m => ∑ j, P e j) _ e :=
    .fun_sum fun j _ => hasFDerivAt_pi'.1 P.hasFDerivAt j
  have h4 : HasFDerivAt (fun e => ∑ j, g (C i e) j) _ e := .fun_sum fun j _ =>
    hasFDerivAt_pi'.1 h2 j
  have h5 : HasFDerivAt (ambientChange i f g r) _ e := hasFDerivAt_fst.prodMk
    ((hasFDerivAt_pi.2 h1).prodMk (h2.add ((h3.sub h4).smul_const
      (Pi.single 0 1 : Fin (l + 1) → ℝ))))
  rw [h5.fderiv]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [P, C]

/-- The map of ambient spaces extends the change of coordinates. -/
theorem ambientChange_toAmbient {φ : Fin d → ℝ → ExtSimplex m → ℝ}
    {γ : ℝ → ExtSimplex m → ExtSimplex l} (hf : ∀ j x s, f j (x, s.1) = φ j x s)
    (hg : ∀ x s, g (x, s.1) = (γ x s).1) (x : Total r d m) :
    ambientChange i f g r x.toAmbient = Total.toAmbient (x.1, changeMap i φ γ x.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => hf j _ _) ?_)
  change g (x.2.1 i, x.2.2.1) + (∑ j, x.2.2.1 j - ∑ j, g (x.2.1 i, x.2.2.1) j) • _ = _
  rw [hg, x.2.2.2, (γ _ _).2, sub_self, zero_smul, add_zero]
  rfl

/-- The preimage of a family under the map of ambient spaces. -/
theorem ambientChange_preimage_image {φ : Fin d → ℝ → ExtSimplex m → ℝ}
    {γ : ℝ → ExtSimplex m → ExtSimplex l} (hf : ∀ j x s, f j (x, s.1) = φ j x s)
    (hg : ∀ x s, g (x, s.1) = (γ x s).1) (M : Set (Total r d l)) :
    ambientChange i f g r ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' {x | (x.1, changeMap i φ γ x.2) ∈ M} := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxe⟩
    have h1 : ∑ j, e.2.2 j = 1 := by
      rw [← sum_ambientChange (i := i) (f := f) (g := g), ← hxe]
      exact x.2.2.2
    refine ⟨(e.1, e.2.1, ⟨e.2.2, h1⟩), ?_, rfl⟩
    rwa [mem_ofPred_eq, ← Total.toAmbient_injective
      (hxe.trans (ambientChange_toAmbient hf hg (e.1, e.2.1, ⟨e.2.2, h1⟩)))]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (ambientChange_toAmbient hf hg x).symm⟩

end Ambient

/-- The derivative of a smooth function of a height and a parameter, split into the two. -/
theorem fderiv_track {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : ℝ × V → F} (hG : ContDiff ℝ ∞ G) (x a : ℝ) (s v : V) :
    fderiv ℝ G (x, s) (a, v) = a • deriv (fun y => G (y, s)) x + fderiv ℝ G (x, s) (0, v) := by
  have h : HasDerivAt (fun y => G (y, s)) (fderiv ℝ G (x, s) (1, 0)) x :=
    ((hG.differentiable (by simp)) (x, s)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))
  rw [h.deriv, ← map_smul, ← map_add]
  simp

variable {i : Fin d} {K : ∀ j, IntSimplex (k' j) m} {φ : Fin d → ℝ → ExtSimplex m → ℝ}
  {γ : ℝ → ExtSimplex m → ExtSimplex l}

/-- The pullback of a family along a change of coordinates has equations like those of
`exists_equation`. -/
theorem exists_equation_change (σ : PBordSimplex r n d k l) (h : IsChange i σ.I K φ γ)
    {x : Total r d m} (hx : x.2 ∈ boxFamily K) (hxM : (x.1, changeMap i φ γ x.2) ∈ σ.M) :
    ∃ (c : ℕ) (F : Ambient r d m → Fin c → ℝ), c + (n + m) = Module.finrank ℝ (Ambient r d m) ∧
      IsLocalEquation (Total.toAmbient ''
        {x | x.2 ∈ boxFamily K ∧ (x.1, changeMap i φ γ x.2) ∈ σ.M}) x.toAmbient F ∧
      (∀ e, fderiv ℝ F x.toAmbient e = 0 → ∑ j, e.2.2 j = 0) ∧
      ∀ (t : Fin d → ℝ) (v : Fin (m + 1) → ℝ), ∑ j, v j = 0 → ∃ e, fderiv ℝ F x.toAmbient e = 0 ∧
        e.2.2 = v ∧ ∀ j j', j' ≤ j → x.2.1 j' ∈ cuts (K j') x.2.2 → e.2.1 j = t j := by
  choose f hf hfφ using h.smooth_φ
  obtain ⟨g, hg, hgγ⟩ := h.smooth_γ
  obtain ⟨c, F, hc, ⟨hF, hFs, U, hU, hxU, hMU⟩, hsum, hdir⟩ := exists_equation σ hxM
  obtain ⟨W, hW, hWK⟩ := exists_isOpen_ambient_box r K
  have hΦ := contDiff_ambientChange (r := r) (i := i) hf hg
  have hx' := ambientChange_toAmbient (r := r) (i := i) hfφ hgγ x
  set Φ := ambientChange i f g r
  -- every value of the equation is reached with prescribed directions
  have key : ∀ (y : Ambient r d l) (t : Fin d → ℝ) (v : Fin (m + 1) → ℝ), ∑ j, v j = ∑ j, y.2.2 j →
      ∃ e : Ambient r d m, fderiv ℝ F (Φ x.toAmbient) (fderiv ℝ Φ x.toAmbient e) =
        fderiv ℝ F (Φ x.toAmbient) y ∧ e.2.2 = v ∧
          ∀ j j', j' ≤ j → x.2.1 j' ∈ cuts (K j') x.2.2 → e.2.1 j = t j := by
    intro y t v hv
    let A : Fin d → Prop := fun j => ∃ j' ≤ j, φ j' (x.2.1 j') x.2.2 ∈
      cuts (σ.I j') (γ (x.2.1 i) x.2.2)
    let w : Fin (l + 1) → ℝ := fderiv ℝ g (x.2.1 i, x.2.2.1) (t i, v)
    obtain ⟨e, he, he₂, he₁⟩ := hdir (fun j => y.2.1 j - fderiv ℝ (f j) (x.2.1 j, x.2.2.1) (t j, v))
      (y.2.2 - (w + (∑ j, v j - ∑ j, w j) • (Pi.single 0 1 : Fin (l + 1) → ℝ))) (by
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv])
    let t' : Fin d → ℝ := fun j => open scoped Classical in if A j then t j else
      (y.2.1 j - e.2.1 j - fderiv ℝ (f j) (x.2.1 j, x.2.2.1) (0, v)) /
        deriv (φ j · x.2.2) (x.2.1 j)
    have hA : ∀ j, A j → t' j = t j := fun j hj => if_pos hj
    have ht : fderiv ℝ Φ x.toAmbient (y.1 - e.1, t', v) = y - e := by
      have hw : fderiv ℝ g (x.2.1 i, x.2.2.1) (t' i, v) = w := by
        by_cases hi : A i
        · rw [hA i hi]
        · have h0 := h.rest _ hx fun hi' => hi ⟨i, le_rfl, hi'⟩
          have h1 : ∀ a, fderiv ℝ g (x.2.1 i, x.2.2.1) (a, v) =
              fderiv ℝ g (x.2.1 i, x.2.2.1) (0, v) := fun a => by
            rw [fderiv_track hg]
            simp only [hgγ]
            rw [h0, smul_zero, zero_add]
          exact (h1 _).trans (h1 _).symm
      rw [fderiv_ambientChange hf hg]
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_)
      · change fderiv ℝ (f j) (x.2.1 j, x.2.2.1) (t' j, v) = y.2.1 j - e.2.1 j
        by_cases hj : A j
        · obtain ⟨j', hj', hj''⟩ := hj
          rw [hA j ⟨j', hj', hj''⟩, he₁ j j' hj' hj'', sub_sub_cancel]
        · have h0 : deriv (φ j · x.2.2) (x.2.1 j) ≠ 0 := fun h0 => hj ⟨j, le_rfl, h.rise _ hx j h0⟩
          have h1 : t' j = _ := if_neg hj
          rw [fderiv_track (hf j), h1]
          simp only [hfφ, smul_eq_mul]
          rw [div_mul_cancel₀ _ h0, sub_add_cancel]
      · change fderiv ℝ g (x.2.1 i, x.2.2.1) (t' i, v) +
          (∑ j, v j - ∑ j, fderiv ℝ g (x.2.1 i, x.2.2.1) (t' i, v) j) • _ = y.2.2 - e.2.2
        rw [hw, he₂, sub_sub_cancel]
    refine ⟨(y.1 - e.1, t', v), ?_, rfl, fun j j' hj hj' => if_pos ⟨j', hj, h.cut _ hx j' hj'⟩⟩
    rw [ht, map_sub, hx', he, sub_zero]
  have hFΦ : fderiv ℝ (F ∘ Φ) x.toAmbient =
      (fderiv ℝ F (Φ x.toAmbient)).comp (fderiv ℝ Φ x.toAmbient) :=
    fderiv_comp _ (hF.differentiable (by simp) _) (hΦ.differentiable (by simp) _)
  refine ⟨c, F ∘ Φ, ?_, ⟨hF.comp hΦ, fun y => ?_, Φ ⁻¹' U ∩ W, (hU.preimage hΦ.continuous).inter hW,
    ⟨?_, (hWK x).2 hx⟩, ?_⟩, fun e he => ?_, fun t v hv => ?_⟩
  · rw [finrank_ambient] at hc ⊢
    omega
  · obtain ⟨y, rfl⟩ := hFs y
    obtain ⟨e, he, -⟩ := key y 0 (Pi.single 0 (∑ j, y.2.2 j)) (by simp)
    exact ⟨e, by rw [hFΦ, ← hx']; exact he⟩
  · rwa [mem_preimage, hx']
  · have hM : Total.toAmbient '' {x | x.2 ∈ boxFamily K ∧ (x.1, changeMap i φ γ x.2) ∈ σ.M} =
        Φ ⁻¹' (Total.toAmbient '' σ.M) ∩ W := by
      rw [ambientChange_preimage_image hfφ hgγ, ← Total.image_inter_box _ K hWK]
      exact congrArg _ (Set.ext fun x => and_comm)
    ext e
    have := Set.ext_iff.1 hMU (Φ e)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply, hM] at this ⊢
    tauto
  · rw [hFΦ, ContinuousLinearMap.comp_apply, hx'] at he
    have := hsum _ he
    rw [fderiv_ambientChange hf hg] at this
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using this
  · obtain ⟨e, he, he'⟩ := key 0 t v (by simpa using hv)
    exact ⟨e, by rw [hFΦ]; simpa using he, he'⟩

/-- **The pullback of a family** of embedded bordisms along a change of coordinates. -/
def change (σ : PBordSimplex r n d k l) (h : IsChange i σ.I K φ γ) : PBordSimplex r n d k' m where
  I := K
  M := {x | x.2 ∈ boxFamily K ∧ (x.1, changeMap i φ γ x.2) ∈ σ.M}
  subset_box x hx := hx.1
  isBounded := σ.isBounded.subset <| by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨_, hx.2, rfl⟩
  isClosed x hx hxK := by
    refine ⟨hxK, σ.isClosed _ ?_ (h.box _ hxK)⟩
    have h1 : Continuous fun x : Total r d m => (x.1, changeMap i φ γ x.2) :=
      continuous_fst.prodMk (h.continuous.comp continuous_snd)
    exact h1.closure_preimage_subset _ (closure_mono (fun y hy => hy.2) hx)
  proper C hC hCc := by
    have h1 := ((σ.proper (changeMap i φ γ '' C) (image_subset_iff.2 fun y hy => h.box y (hC hy))
      (hCc.image h.continuous)).prod hCc).inter_right (isClosed_eq
        (continuous_snd.comp continuous_fst) (h.continuous.comp continuous_snd))
    have h2 := h1.image (f := fun z : Total r d l × (Fin d → ℝ) × ExtSimplex m => (z.1.1, z.2))
      (by fun_prop)
    refine (congrArg IsCompact (Set.ext fun x => Iff.intro ?_ fun hx => ?_)).mp h2
    · rintro ⟨z, ⟨⟨⟨hz, -⟩, hzC⟩, hzG⟩, rfl⟩
      refine ⟨⟨hC hzC, ?_⟩, hzC⟩
      rwa [show (z.1.1, changeMap i φ γ z.2) = z.1 from Prod.ext rfl hzG.symm]
    · exact ⟨((x.1, changeMap i φ γ x.2), x.2), ⟨⟨⟨hx.1.2, x.2, hx.2, rfl⟩, hx.2⟩, rfl⟩, rfl⟩
  submersion x hx := by
    obtain ⟨c, F, hc, hF, h1, h2⟩ := exists_equation_change σ h hx.1 hx.2
    refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he => (mem_simplexDirection _).2 (h1 e he),
      fun v hv => ?_⟩
    obtain ⟨e, he, hev, -⟩ := h2 0 v ((mem_simplexDirection _).1 hv)
    exact ⟨e, he, hev⟩
  cut_submersive j c x hx ha hb := by
    obtain ⟨c', F, hc, hF, h1, h2⟩ := exists_equation_change σ h hx.1 hx.2
    refine ⟨⟨x, hx, rfl⟩, c', F, hc, hF,
      fun e he => ⟨trivial, (mem_simplexDirection _).2 (h1 e he)⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hev, het⟩ := h2 (fun j' => open scoped Classical in
      if h : j ≤ j' then w.1 ⟨j', h⟩ else 0) w.2 ((mem_simplexDirection _).1 hw.2)
    exact ⟨e, he, Prod.ext (funext fun j' => (het j' j j'.2 (mem_iUnion.2 ⟨c, ha, hb⟩)).trans
      (dif_pos j'.2)) hev⟩

/-- Equal changes of coordinates give equal pullbacks. -/
theorem change_congr {σ : PBordSimplex r n d k l} {K' : ∀ j, IntSimplex (k' j) m}
    {φ' : Fin d → ℝ → ExtSimplex m → ℝ} {γ' : ℝ → ExtSimplex m → ExtSimplex l}
    {h : IsChange i σ.I K φ γ} {h' : IsChange i σ.I K' φ' γ'} (hK : K = K') (hφ : φ = φ')
    (hγ : γ = γ') : change σ h = change σ h' := by
  subst hK hφ hγ
  rfl

/-- The identity changes nothing. -/
theorem change_eq_self {σ : PBordSimplex r n d k l} {K : ∀ j, IntSimplex (k j) l}
    {φ : Fin d → ℝ → ExtSimplex l → ℝ} {h : IsChange i σ.I K φ fun _ s => s} (hK : K = σ.I)
    (hφ : ∀ j x s, φ j x s = x) : change σ h = σ := by
  obtain rfl : φ = fun _ x _ => x := funext fun j => funext fun x => funext fun s => hφ j x s
  subst hK
  exact PBordSimplex.ext rfl (Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨σ.subset_box x hx, hx⟩⟩)

end AdditionalLemmas.PBordSegal
