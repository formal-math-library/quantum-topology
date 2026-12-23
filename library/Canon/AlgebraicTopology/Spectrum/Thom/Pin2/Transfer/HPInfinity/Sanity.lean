import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer.HPInfinity
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer.Sanity

noncomputable section

namespace ComplementaryLemmas

universe v u

open CategoryTheory Limits Quaternion Unitary

/-- The group of unit quaternions. -/
abbrev SU2 : Subgroup (unitary ℍ[ℝ]) := ⊤

/-- The inclusion of the unit sphere of `ℍ^n` in that of `ℍ^∞`. -/
def stage (n : ℕ) : sp1UnitSphere n ⟶ sp1UniversalSpace :=
  colimit.ι (Functor.ofSequence sanitySp1Incl) n

/-- The unit sphere of `ℍ^∞` with the action of `Pin(2)`. -/
abbrev restrictedSphere : Action TopCat.{0} pin2 :=
  (Action.res TopCat.{0} (Subgroup.inclusion (le_top : pin2 ≤ SU2))).obj sp1UniversalSpace

/-- The identity of the unit sphere of `ℍ^∞`, from the `Pin(2)`-space
`Quaternion.pin2UniversalSpace` to the `SU(2)`-space `Quaternion.sp1UniversalSpace`. -/
def pin2UniversalMap : pin2UniversalSpace ⟶ restrictedSphere :=
  colimit.desc (Functor.ofSequence unitSphereHIncl) ⟨_, NatTrans.ofSequence
    (fun n => (Action.res TopCat.{0} (Subgroup.inclusion (le_top : pin2 ≤ ⊤))).map (stage n))
    fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      have h := colimit.w (Functor.ofSequence sanitySp1Incl) (homOfLE n.le_succ)
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact congrArg (Action.res TopCat.{0} (Subgroup.inclusion (le_top : pin2 ≤ ⊤))).map h⟩

/-- The map `pin2UniversalMap` is an isomorphism: the unit sphere of `ℍ^∞` with the action of
`Pin(2)` is the restriction of the one with the action of `SU(2)`. -/
theorem isIso_pin2UniversalMap : IsIso pin2UniversalMap := by
  let r : Action TopCat.{0} SU2 ⥤ Action TopCat.{0} pin2 :=
    Action.res TopCat.{0} (Subgroup.inclusion (le_top : pin2 ≤ ⊤))
  have : PreservesColimit (Functor.ofSequence sanitySp1Incl) r :=
    Action.preservesColimit_of_preserves r _
      (show PreservesColimit (Functor.ofSequence sanitySp1Incl) (Action.forget TopCat.{0} SU2) from
        inferInstance)
  let α : Functor.ofSequence unitSphereHIncl ⟶ Functor.ofSequence sanitySp1Incl ⋙ r :=
    NatTrans.ofSequence (fun n => 𝟙 (unitSphereH n)) fun n => by
      rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ,
        Functor.ofSequence_map_homOfLE_succ]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hα (n : ℕ) : IsIso (α.app n) := inferInstanceAs (IsIso (𝟙 (unitSphereH n)))
  have := NatIso.isIso_of_isIso_app α
  let h := colimit.isColimit (Functor.ofSequence unitSphereHIncl)
  let h' := isColimitOfPreserves r (colimit.isColimit (Functor.ofSequence sanitySp1Incl))
  have he : pin2UniversalMap = (IsColimit.coconePointsIsoOfNatIso h h' (asIso α)).hom :=
    colimit.hom_ext fun n => by
      have h1 := IsColimit.comp_coconePointsIsoOfNatIso_hom h h' (asIso α) n
      refine (colimit.ι_desc _ n).trans (Eq.trans ?_ h1.symm)
      exact (Category.id_comp _).symm
  rw [he]
  exact Iso.isIso_hom _

/-- A compact space over the unit sphere of `ℍ^∞` has an equivariant map to the unit sphere of `ℍ^n`
for some `n`. -/
theorem exists_hom_sp1UnitSphere {P : Action TopCat.{0} SU2} [CompactSpace P.V]
    (f : P ⟶ sp1UniversalSpace) : ∃ n, Nonempty (P ⟶ sp1UnitSphere n) := by
  let h : P ⟶ sanitySp1NzSpace := f ≫ colimit.desc _ sanitySp1NzCocone
  let x (p : P.V) : {x : ℕ → ℍ[ℝ] // x ≠ 0} := h.hom.hom p
  have hx (i : ℕ) : Continuous fun p => (x p).1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp h.hom.hom.continuous)
  have hxg (g : SU2) (p : P.V) (i : ℕ) : (x ((P.ρ g).hom p)).1 i = (g : ℍ[ℝ]) * (x p).1 i :=
    congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom (h.comm g) p)) i
  let s (n : ℕ) (p : P.V) : ℝ := ∑ i ∈ Finset.range n, ‖(x p).1 i‖ ^ 2
  have hs (n : ℕ) : Continuous (s n) := continuous_finsetSum _ fun i _ => (hx i).norm.pow 2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p, 0 < s n p := by
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (fun n => {p | 0 < s n p})
      (fun n => isOpen_lt continuous_const (hs n))
      (fun p _ => by
        obtain ⟨i, hi⟩ : ∃ i, (x p).1 i ≠ 0 := by
          by_contra hc
          push Not at hc
          exact (x p).2 (funext hc)
        have h1 : 0 < s (i + 1) p := Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨i, Finset.self_mem_range_succ i, pow_pos (norm_pos_iff.2 hi) 2⟩
        exact Set.mem_iUnion.2 ⟨i + 1, h1⟩)
      (directed_of_isDirected_le fun m n hmn p (hp : 0 < s m p) =>
        show 0 < s n p from hp.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 hmn) fun _ _ _ => sq_nonneg _))
    exact ⟨n, fun p => hn (Set.mem_univ p)⟩
  have hsg (g : SU2) (p : P.V) : s n ((P.ρ g).hom p) = s n p := Finset.sum_congr rfl fun i _ => by
    rw [hxg, norm_mul, CStarRing.norm_coe_unitary, one_mul]
  let y (p : P.V) (i : Fin n) : ℍ[ℝ] := (√(s n p))⁻¹ • (x p).1 i
  have hy (p : P.V) : ∑ i, ‖y p i‖ ^ 2 = 1 := by
    simp only [y, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hn p).le]
    rw [← Finset.sum_range fun i => ‖(x p).1 i‖ ^ 2]
    exact inv_mul_cancel₀ (hn p).ne'
  have hyc (i : Fin n) : Continuous fun p => y p i := by
    have h := ((hs n).sqrt.inv₀ fun p => (Real.sqrt_pos.2 (hn p)).ne').smul (hx i)
    exact h
  refine ⟨n, ⟨⟨TopCat.ofHom ⟨fun p => ⟨y p, hy p⟩, (continuous_pi hyc).subtype_mk _⟩,
    fun g => ?_⟩⟩⟩
  ext p
  refine Subtype.ext (funext fun i => ?_)
  change (√(s n ((P.ρ g).hom p)))⁻¹ • (x ((P.ρ g).hom p)).1 i =
    (g : ℍ[ℝ]) * ((√(s n p))⁻¹ • (x p).1 i)
  rw [hsg, hxg, mul_smul_comm]

/-- **Collapses over `ESU(2)`.** Each compact space over the unit sphere of `ℍ^∞` has a collapse for
`SU(2) ⊇ Pin(2)`. -/
theorem exists_pin2Collapse {P : Action TopCat.{0} SU2} [CompactSpace P.V] [T2Space P.V]
    (hP : Continuous fun q : SU2 × P.V => (P.ρ q.1).hom q.2) (f : P ⟶ sp1UniversalSpace) :
    ∃ N, Nonempty (AdjointCollapse (le_top : pin2 ≤ ⊤) P N) := by
  obtain ⟨n, ⟨g⟩⟩ := exists_hom_sp1UnitSphere f
  obtain ⟨-, -, R, -⟩ := exists_pin2Transfer n (𝟭 _)
  obtain ⟨N, c, -⟩ := R.collapse P g inferInstance inferInstance hP
  exact ⟨N, ⟨c⟩⟩

/-- The Lie algebra of `Pin(2)` is the line of the real multiples of `i`. -/
def pin2LieLine : ℝ ≃ₜ lieAlgebra pin2 where
  toFun t := t • (⟨sanityI, sanityI_mem_lieAlgebra_pin2⟩ : lieAlgebra pin2)
  invFun X := (X : ℍ[ℝ]).imI
  left_inv t := mul_one t
  right_inv X := Subtype.ext (Pin2Collapse.mem_lieAlgebra_pin2.1 X.2).symm
  continuous_toFun := continuous_id.smul continuous_const
  continuous_invFun := continuous_imI.comp continuous_subtype_val

/-- `Pin(2)` acts on its Lie algebra by the sign representation. -/
theorem pin2LieLine_sign (q : pin2) (t : ℝ) :
    pin2LieLine (pin2Sign q t) = adjointRep pin2 q (pin2LieLine t) := by
  have h := (pin2Sign q).map_smul t 1
  rw [smul_eq_mul, mul_one] at h
  refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val ((adjointRep pin2 q).map_smul t _)).symm)
  rw [Submodule.coe_smul, adjointRep_pin2_eq_sign, smul_smul, ← smul_eq_mul, ← h]
  rfl

/-- The isomorphism of the sign representation with the Lie algebra of `Pin(2)`. -/
def pin2SignIso : pin2SignSpace ≅ adjointSpace pin2 :=
  Action.mkIso (TopCat.isoOfHomeo pin2LieLine) fun q => TopCat.ext (pin2LieLine_sign q)

/-- **The target of the transfer.** The adjoint bundle of `Pin(2)` is the line bundle `λ` over
`BPin(2)`. -/
theorem exists_iso_pin2LineBundle :
    ∃ e : pin2LineBundle ≅ adjointBundle pin2 restrictedSphere,
      e.hom ≫ adjointBundleProj pin2 _ =
          pin2LineBundleProj ≫ Action.orbitSpace.map pin2UniversalMap ∧
        ∀ c, e.hom ≫ adjointBundleSMul pin2 _ c = pin2LineBundleSMul c ≫ e.hom := by
  have := isIso_pin2UniversalMap
  exact ⟨Action.orbitSpace.mapIso (MonoidalCategory.tensorIso (asIso pin2UniversalMap) pin2SignIso),
    TopCat.ext (Quot.ind fun _ => rfl), fun c => TopCat.ext (Quot.ind fun a =>
      congrArg (transferSanityAdMk pin2 restrictedSphere (pin2UniversalMap.hom.hom a.1))
        (smul_smul c (show ℝ from a.2) _))⟩

/-- **The transfer over `ℍP^(n-1)`** is a Pontryagin–Thom collapse. -/
theorem stage_transfer {D : Type u} [Category.{v} D] {Φ : Topology.FormalSuspension.{0} ⥤ D}
    (R : HPInfinityTransfer Φ) (n : ℕ) :
    ∃ (N : ℕ) (c : AdjointCollapse (le_top : pin2 ≤ SU2) (sp1UnitSphere n) N),
      Φ.map (suspensionSpectrum.map (adjointThomMap SU2 (stage n))) ≫ R.tr =
        Φ.map (desuspend c.map ≫ suspensionSpectrum.map (adjointThomMap pin2
          ((Action.res TopCat.{0} (Subgroup.inclusion le_top)).map (stage n)))) :=
  have : T2Space (sp1UnitSphere n).V := inferInstanceAs (T2Space (Pin2Collapse.Sphere n))
  R.collapse (sp1UnitSphere n) (stage n) (Pin2Collapse.compactSpace_sp1UnitSphere n) this
    (continuous_sp1UnitSphere n)

end ComplementaryLemmas
