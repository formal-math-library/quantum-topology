/-
Cusp data from the ends of a manifold and short loops on them.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Diagram.MoveBound.Proofs.Tower.BoundedIsometry
import Canon.Diagram.MoveBound.Proofs.Tower.CuspBasis
import Canon.Diagram.MoveBound.Proofs.Tower.EndLattice
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData

/-!
# The cusps of a piece

Let the ends of a hyperbolic manifold of finite volume be products with compact connected
cross-sections and compact complement, and let two loops generate the group of each cross-section.
The elements of the group that their lifts give are the meridians and longitudes of cusp data
indexed by the ends: they generate the lattices of the cusps, and distinct ends have distinct cusps.

## Main results

* `LowDimensionalTopology.Tower.exists_isCuspData_of_ends`
-/

noncomputable section

open Set Topology Hyperbolic Hyperbolic.CompleteStructure
open Canon (IsCuspData)
open Canon.UpperHalfSpace3 (toIsometryEquiv translationMatrix translationMatrix_add)
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

section Lattice

variable {ι : Type*} {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- Cusp data with the cusps indexed anew. -/
theorem isCuspData_comp_equiv {κ : Type*} (hD : IsCuspData Γ g h m l τ) (E : κ ≃ ι) :
    IsCuspData Γ (g ∘ E) (h ∘ E) (m ∘ E) (l ∘ E) (τ ∘ E) where
  properlyDiscontinuous := hD.properlyDiscontinuous
  eq_one_of_smul_eq := hD.eq_one_of_smul_eq
  height_pos i := hD.height_pos (E i)
  tau_im_ne_zero i := hD.tau_im_ne_zero (E i)
  meridian_smul i := hD.meridian_smul (E i)
  longitude_smul i := hD.longitude_smul (E i)
  eq_of_height_le i j γ p hi hj := by
    obtain ⟨hij, a, b, hab⟩ := hD.eq_of_height_le (E i) (E j) γ p hi hj
    exact ⟨E.injective hij, a, b, hab⟩
  exists_isCompact := by
    obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
    refine ⟨K, hK, fun p => ?_⟩
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov p
    · exact ⟨γ, Or.inl hγ⟩
    · exact ⟨γ, Or.inr ⟨E.symm i, by simpa using hi⟩⟩

/-- The lattice of a cusp is the group of pairs of integers. -/
def latticeHom (hD : IsCuspData Γ g h m l τ) (i : ι) : Multiplicative (ℤ × ℤ) →* Γ :=
  MonoidHom.mk' (fun x => m i ^ x.toAdd.1 * l i ^ x.toAdd.2) fun x y => Subtype.ext <| by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rw [Subgroup.coe_mul Γ (m i ^ x.toAdd.1 * l i ^ x.toAdd.2),
      ← toIsometryEquiv_conj_translation hD, ← toIsometryEquiv_conj_translation hD,
      ← toIsometryEquiv_conj_translation hD, ← map_mul toIsometryEquiv,
      show ((x.toAdd.1 + y.toAdd.1 : ℤ) : ℂ) + ((x.toAdd.2 + y.toAdd.2 : ℤ) : ℂ) * τ i =
        (x.toAdd.1 + x.toAdd.2 * τ i) + (y.toAdd.1 + y.toAdd.2 * τ i) by push_cast; ring,
      translationMatrix_add]
    congr 1
    group

/-- The value of the lattice. -/
theorem latticeHom_apply (hD : IsCuspData Γ g h m l τ) (i : ι) (a b : ℤ) :
    latticeHom hD i (Multiplicative.ofAdd (a, b)) = m i ^ a * l i ^ b :=
  rfl

/-- Distinct pairs of integers give distinct elements. -/
theorem latticeHom_injective (hD : IsCuspData Γ g h m l τ) (i : ι) :
    Function.Injective (latticeHom hD i) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  have h' := congrArg Canon.UpperHalfSpace3.base
    ((hD.lattice_smul i x.toAdd.1 x.toAdd.2 default).symm.trans
      (congrArg (fun γ : Γ => (g i)⁻¹ • γ • (default : Canon.UpperHalfSpace3))
        ((latticeHom_apply hD i x.toAdd.1 x.toAdd.2).symm.trans hx)))
  simp only [one_smul, Canon.UpperHalfSpace3.translationMatrix_smul_base, mul_one,
    add_eq_left] at h'
  have hb : x.toAdd.2 = 0 := by
    have := congrArg Complex.im h'
    simpa [hD.tau_im_ne_zero i] using this
  refine Multiplicative.toAdd.injective (Prod.ext ?_ hb)
  rw [hb] at h'
  simpa using h'

/-- Two vectors that generate the plane lattice have determinant `±1`. -/
theorem det_eq_one_or_of_closure {p q r s : ℤ}
    (h : ∀ x : Multiplicative (ℤ × ℤ), x ∈ Subgroup.closure
      ({Multiplicative.ofAdd (p, q), Multiplicative.ofAdd (r, s)} : Set _)) :
    p * s - q * r = 1 ∨ p * s - q * r = -1 := by
  have hc : ∀ v : ℤ × ℤ, ∃ x y : ℤ, v = x • (p, q) + y • (r, s) := by
    intro v
    obtain ⟨x, y, hxy⟩ := Subgroup.mem_closure_pair.1 (h (Multiplicative.ofAdd v))
    exact ⟨x, y, (congrArg Multiplicative.toAdd hxy).symm⟩
  obtain ⟨x, y, hxy⟩ := hc (1, 0)
  obtain ⟨u, v, huv⟩ := hc (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hxy huv
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (x * v - y * u) ?_)
  linear_combination (-(u * q + v * s)) * hxy.1 - huv.2 + (u * p + v * r) * hxy.2

end Lattice

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The elements of all loops lie in a group that has those of generators. -/
theorem mem_of_liftsTo {A : Type*} [TopologicalSpace A] {e : A × ℝ → X} (he : Continuous e)
    {a₀ : A} {t : ℝ} {q : UpperHalfSpace} (hq : S.proj q = e (a₀, t)) {γ₀ γ₁ : Path a₀ a₀}
    (hgen : ∀ x : FundamentalGroup A a₀, x ∈ Subgroup.closure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)} : Set _))
    {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hH : H ≤ S.Γ)
    {g₀ g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h₀ : g₀ ∈ H) (h₁ : g₁ ∈ H)
    (hl₀ : LiftsTo S (loopAt he γ₀ t) q g₀) (hl₁ : LiftsTo S (loopAt he γ₁ t) q g₁)
    (c : Path a₀ a₀) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (hc : LiftsTo S (loopAt he c t) q γ) : γ ∈ H := by
  let K : Subgroup (FundamentalGroup A a₀) :=
    { carrier := {x | ∃ (c : Path a₀ a₀) (f : _), f ∈ H ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) = x ∧
        LiftsTo S (loopAt he c t) q f}
      one_mem' := ⟨Path.refl a₀, 1, H.one_mem, rfl, by
        convert liftsTo_refl (S := S) hq using 1
        exact Path.ext (funext fun _ => rfl)⟩
      mul_mem' := by
        rintro _ _ ⟨c, f, hf, rfl, hc⟩ ⟨c', f', hf', rfl, hc'⟩
        refine ⟨c'.trans c, f' * f, H.mul_mem hf' hf, rfl, ?_⟩
        convert hc'.trans hc (hH hf') using 1
        exact Path.map_trans _ _ _
      inv_mem' := by
        rintro _ ⟨c, f, hf, rfl, hc⟩
        refine ⟨c.symm, f⁻¹, H.inv_mem hf, rfl, ?_⟩
        convert hc.symm (hH hf) using 1
        exact (Path.map_symm _ _).symm }
  have hK : Subgroup.closure ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)} : Set _) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨γ₀, g₀, h₀, rfl, hl₀⟩
    · exact ⟨γ₁, g₁, h₁, rfl, hl₁⟩
  obtain ⟨c', f, hf, hcc, hc'⟩ := hK (hgen
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)))
  have hhom : c'.Homotopic c := Quotient.exact hcc
  exact (hc'.congr (hH hf) (hhom.map ⟨fun a => e (a, t), by fun_prop⟩)).eq hc (hH hf) hγ ▸ hf

/-- **The cusps of a piece.**  The elements of two generating loops on each end are the meridians
and longitudes of cusp data indexed by the ends. -/
theorem exists_isCuspData_of_ends (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤)
    {C : Type*} [Finite C] {A : C → Type*} [∀ c, TopologicalSpace (A c)]
    [∀ c, CompactSpace (A c)] [∀ c, ConnectedSpace (A c)] {e : ∀ c, A c × ℝ → X}
    (he : ∀ c, IsOpenEmbedding (e c)) (hcl : ∀ c, ∀ t : ℝ, IsClosed (e c '' {p | t ≤ p.2}))
    (hdisj : Pairwise fun c c' => Disjoint (range (e c)) (range (e c')))
    (hrest : IsCompact (⋃ c, e c '' {p | 0 < p.2})ᶜ)
    (a₀ : ∀ c, A c) (t : C → ℝ) (q : C → UpperHalfSpace)
    (hq : ∀ c, S.proj (q c) = e c (a₀ c, t c)) (γ₀ γ₁ : ∀ c, Path (a₀ c) (a₀ c))
    (hgen : ∀ c, ∀ x : FundamentalGroup (A c) (a₀ c), x ∈ Subgroup.closure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₀ c)),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁ c))} : Set _))
    (m l : C → S.Γ) (hm : ∀ c, LiftsTo S (loopAt (he c).continuous (γ₀ c) (t c)) (q c) (m c).1)
    (hl : ∀ c, LiftsTo S (loopAt (he c).continuous (γ₁ c) (t c)) (q c) (l c).1) :
    ∃ (g : C → SL(2, ℂ)) (h : C → ℝ) (τ : C → ℂ), IsCuspData (otherGroup S.Γ) g h
      (fun c => otherGroupEquiv S.Γ (m c)) (fun c => otherGroupEquiv S.Γ (l c)) τ := by
  classical
  obtain ⟨k, ⟨B⟩⟩ := S.exists_cuspBasis_of_le hΓ hS
  obtain ⟨g, a, b, M₀, e', H, hc, hMer, hLon, -⟩ := B.exists_isHoroballTruncationBy
  have hb : ∀ i, 0 < ‖b i‖ := fun i => norm_pos_iff.2 (H.meridian_ne_zero i)
  have hD₀ := H.isCuspData (h' := fun i => 2 / ‖b i‖) fun i => by
    rw [mul_div_cancel₀ _ (hb i).ne']
  simp only [← hMer, ← hLon] at hD₀
  choose i δ hδ hin hout hto hfrom using fun c =>
    exists_lattice_of_end hc (he c) (hcl c) (a₀ c) (t c) (hq c)
  -- distinct ends have distinct cusps and every cusp has an end
  have hne : ∀ j T, (S.deepCusp (g j) T).Nonempty := fun j T =>
    ⟨_, _, ⟨UpperHalfSpace.mk 0 (max T 0 + 1) (by positivity),
      (le_max_left T 0).trans_lt (lt_add_one _), rfl⟩, rfl⟩
  have hinj : Function.Injective i := fun c c' hcc => by
    by_contra hne'
    obtain ⟨T, -, hT⟩ := hout c 0
    obtain ⟨T', -, hT'⟩ := hout c' 0
    obtain ⟨x, hx⟩ := hne (i c) (max T T')
    exact disjoint_left.1 (hdisj hne')
      (image_subset_range _ _ (hT (S.deepCusp_subset_deepCusp _ (le_max_left _ _) hx)))
      (image_subset_range _ _ (hT' (hcc ▸ S.deepCusp_subset_deepCusp _ (le_max_right _ _) hx)))
  have hsurj : Function.Surjective i := fun j => by
    choose t' ht' using fun c => hin c 1 le_rfl
    have hK : IsCompact ((⋃ c, e c '' {p | 0 < p.2})ᶜ ∪ ⋃ c, e c '' (univ ×ˢ Icc 0 (t' c))) :=
      hrest.union (isCompact_iUnion fun c =>
        (isCompact_univ.prod isCompact_Icc).image (he c).continuous)
    obtain ⟨T, hT1, hT⟩ := hc.exists_forall_disjoint_deepCusp hK
    obtain ⟨x, hx⟩ := hne j T
    have hxK := disjoint_left.1 (hT j) hx
    obtain ⟨c, p, hp, rfl⟩ : ∃ c, x ∈ e c '' {p | 0 < p.2} := by
      by_contra hne'
      exact hxK (Or.inl fun hu => hne' (mem_iUnion.1 hu))
    refine ⟨c, by_contra fun hij => disjoint_left.1 (hc.disjoint_deepCusp hij le_rfl hT1)
      (ht' c ⟨p, ?_, rfl⟩) hx⟩
    by_contra hle
    exact hxK (Or.inr (mem_iUnion.2 ⟨c, p, ⟨mem_univ _, le_of_lt hp, not_lt.1 hle⟩, rfl⟩))
  let E : C ≃ Fin k := Equiv.ofBijective i ⟨hinj, hsurj⟩
  let Φ := otherGroupEquiv S.Γ
  let L : ∀ c, Multiplicative (ℤ × ℤ) →* otherGroup S.Γ := fun c => latticeHom hD₀ (i c)
  have hmem : ∀ c (z : S.Γ), LiftsTo S (loopAt (he c).continuous (γ₀ c) (t c)) (q c) z.1 ∨
      LiftsTo S (loopAt (he c).continuous (γ₁ c) (t c)) (q c) z.1 →
      ∃ u v : ℤ, z = (⟨δ c, hδ c⟩ : S.Γ) *
        (B.meridian (i c) ^ u * B.longitude (i c) ^ v) * (⟨δ c, hδ c⟩ : S.Γ)⁻¹ := by
    intro c z hz
    obtain ⟨u, v, huv⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow
      (hc.shift_meridian (i c)) (hc.shift_longitude (i c))).1
      (hz.elim (hto c _ z.1 z.2) (hto c _ z.1 z.2))
    refine ⟨u, v, Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, huv]
    group
  choose p r hpr using fun c => hmem c (m c) (Or.inl (hm c))
  choose x y hxy using fun c => hmem c (l c) (Or.inr (hl c))
  set d : C → S.Γ := fun c => ⟨δ c, hδ c⟩
  have hval : ∀ c (z : Multiplicative (ℤ × ℤ)), Φ.symm (Φ (d c) * L c z * (Φ (d c))⁻¹) =
      d c * (B.meridian (i c) ^ z.toAdd.1 * B.longitude (i c) ^ z.toAdd.2) * (d c)⁻¹ :=
    fun c z => Φ.symm_apply_eq.2 (by
      simp only [map_mul, map_zpow, map_inv]
      rfl)
  have hdet : ∀ c, p c * y c - r c * x c = 1 ∨ p c * y c - r c * x c = -1 := fun c =>
    det_eq_one_or_of_closure fun z => by
      set J : Multiplicative (ℤ × ℤ) →* S.Γ := Φ.symm.toMonoidHom.comp
        ((MulAut.conj (Φ (d c))).toMonoidHom.comp (L c))
      have hJ : ∀ z, J z =
          d c * (B.meridian (i c) ^ z.toAdd.1 * B.longitude (i c) ^ z.toAdd.2) * (d c)⁻¹ := hval c
      have hJi : Function.Injective J := Φ.symm.injective.comp
        ((MulAut.conj (Φ (d c))).injective.comp (latticeHom_injective hD₀ (i c)))
      set G := Subgroup.closure ({Multiplicative.ofAdd (p c, r c),
        Multiplicative.ofAdd (x c, y c)} : Set _)
      have hle : (G.map J).map S.Γ.subtype ≤ S.Γ := by
        rintro _ ⟨z', -, rfl⟩
        exact z'.2
      obtain ⟨ℓ, hℓ⟩ := hfrom c (J z).1 (by
        refine (mem_closure_pair_iff_exists_zpow_mul_zpow (hc.shift_meridian (i c))
          (hc.shift_longitude (i c))).2 ⟨z.toAdd.1, z.toAdd.2, ?_⟩
        simp only [hJ, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, d]
        group)
      obtain ⟨_, ⟨z', hz', rfl⟩, hzz⟩ := mem_of_liftsTo (he c).continuous (hq c) (hgen c) hle
        (g₀ := (m c).1) (g₁ := (l c).1)
        ⟨m c, ⟨_, Subgroup.subset_closure (Or.inl rfl), (hJ _).trans (hpr c).symm⟩, rfl⟩
        ⟨l c, ⟨_, Subgroup.subset_closure (Or.inr rfl), (hJ _).trans (hxy c).symm⟩, rfl⟩
        (hm c) (hl c) ℓ (J z).2 hℓ
      rwa [← hJi (Subtype.ext hzz)]
  have hor : ∀ γ : otherGroup S.Γ, ∃ A, toIsometryEquiv A = γ.1 := fun γ => by
    obtain ⟨A, hA⟩ := hΓ (Φ.symm γ).2
    refine ⟨A, ?_⟩
    rw [← isometryGroupEquiv_moebius, hA]
    exact congrArg Subtype.val (Φ.apply_symm_apply γ)
  obtain ⟨g₁, h₁, hD₁, -⟩ :=
    exists_isCuspData_basis (isCuspData_comp_equiv hD₀ E) p r x y hdet
  choose D hDd using fun c => hor (Φ (d c))
  have hD₂ := isCuspData_conj hD₁ (fun c => Φ (d c)) D hDd
  have hM : (fun c => Φ (m c)) = fun c =>
      Φ (d c) * (Φ (B.meridian (i c)) ^ p c * Φ (B.longitude (i c)) ^ r c) * (Φ (d c))⁻¹ :=
    funext fun c => by rw [hpr c]; simp only [map_mul, map_zpow, map_inv]; rfl
  have hL : (fun c => Φ (l c)) = fun c =>
      Φ (d c) * (Φ (B.meridian (i c)) ^ x c * Φ (B.longitude (i c)) ^ y c) * (Φ (d c))⁻¹ :=
    funext fun c => by rw [hxy c]; simp only [map_mul, map_zpow, map_inv]; rfl
  rw [hM, hL]
  exact ⟨_, _, _, hD₂⟩

end LowDimensionalTopology.Tower

end
