import Canon.AlgebraicTopology.Spectrum.Global.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory Opposite OrthogonalSpectrum
open scoped TensorProduct

noncomputable section

namespace GlobalBasicSanity

/-- The cyclic group of order 2, multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The cyclic group of order 3, multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- `S₃` as an object of `Out`. -/
abbrev outS3 : OutCategory.{0} := ⟨Equiv.Perm (Fin 3)⟩

/-- The trivial group as an object of `Out`. -/
abbrev outTrivial : OutCategory.{0} := ⟨PUnit⟩

/-- `C₂` as an object of `Out`. -/
abbrev outC2 : OutCategory.{0} := ⟨C2⟩

/-- `C₃` as an object of `Out`. -/
abbrev outC3 : OutCategory.{0} := ⟨C3⟩

/-- The orthogonal spectrum with a single point in every level. -/
def pointSpectrum : OrthogonalSpectrum.{0} where
  X _ := PUnit
  top _ := inferInstance
  base _ := PUnit.unit
  act _ _ x := x
  σ _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

/-- Homotopy-group functors constantly `ℤ`. -/
abbrev constZ : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
    OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0} :=
  fun _ _ _ _ => (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- Homotopy-group functors constantly the zero group. -/
abbrev constZero : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
    OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0} :=
  fun _ _ _ _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)

theorem card_C2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; decide

theorem card_C3 : Nat.card C3 = 3 := by rw [Nat.card_eq_fintype_card]; decide

theorem rat_tensor_zmod_two_eq_zero (z : ℚ ⊗[ℤ] AddCommGrpCat.of (ZMod 2)) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul q a =>
    have hq : q = (2 : ℤ) • (q / 2) := by rw [zsmul_eq_mul]; push_cast; ring
    have ha : (2 : ℤ) • a = 0 := by revert a; decide
    rw [hq, TensorProduct.smul_tmul, ha, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- `G` belongs to the global family it generates (`G` is `T1`, so `{1}` is closed). -/
theorem generatedBy_self (G : Type) [Group G] [TopologicalSpace G] [T1Space G] :
    GlobalFamily.generatedBy G G := by
  refine ⟨⊤, by simp, (⊤ : Subgroup G).subtype, continuous_subtype_val,
    fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩, ?_, ?_⟩
  · exact (show IsOpen ((⊤ : Subgroup G) : Set G) by simp).isOpenMap_subtype_val
  · rw [Subgroup.ker_subtype, Subgroup.coe_bot]
    exact isClosed_singleton

/-- The trivial group belongs to `⟨G⟩`. -/
theorem generatedBy_trivial (G : Type) [Group G] [TopologicalSpace G] :
    GlobalFamily.generatedBy G PUnit :=
  ⟨⊤, by simp, 1, continuous_const, fun _ => ⟨1, Subsingleton.elim _ _⟩,
    fun _ _ => isOpen_discrete _, by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isClosed_univ⟩

/-- Every member `K` of `⟨G⟩` is Hausdorff. `K` is the target of a map `f : H → K` from a group
`H` of the family, and the set `{p | f p.1 = f p.2}` is closed, so the diagonal of `K` is closed.
(It fails without the closed kernel: `S¹ ⧸ N` for dense `N` is indiscrete.) -/
theorem generatedBy_t2Space (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Type) [Group K] [TopologicalSpace K] (hK : GlobalFamily.generatedBy G K) :
    T2Space K := by
  obtain ⟨H, -, f, -, hs, ho, hk⟩ := hK
  rw [t2_iff_isClosed_diagonal, ← isOpen_compl_iff]
  have hpre : IsClosed {p : H × H | f p.1 = f p.2} := by
    have e : {p : H × H | f p.1 = f p.2} = (fun p : H × H => p.1⁻¹ * p.2) ⁻¹' (f.ker : Set H) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul,
        map_inv, inv_mul_eq_one]
    rw [e]
    exact hk.preimage (continuous_fst.inv.mul continuous_snd)
  have himg : Prod.map f f '' {p : H × H | f p.1 = f p.2}ᶜ = (Set.diagonal K)ᶜ := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, hab, he⟩
      rw [← he]
      exact hab
    · intro hxy
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      exact ⟨(a, b), hxy, rfl⟩
  rw [← himg]
  exact ho.prodMap ho _ hpre.isOpen_compl

/-- Non-instance: `C₃` is not a quotient of a subgroup of `C₂`, whatever the topologies. -/
theorem not_generatedBy_C2_C3 (t₂ : TopologicalSpace C2) (t₃ : TopologicalSpace C3) :
    ¬ GlobalFamily.generatedBy C2 C3 := by
  rintro ⟨H, -, f, -, hf, -, -⟩
  have h₁ : Nat.card C3 ≤ Nat.card H := Nat.card_le_card_of_surjective f hf
  have h₂ : Nat.card H ≤ Nat.card C2 := Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [card_C2, card_C3] at *
  omega

/-- In `Out(S₃, S₃)` the inner automorphism `c_σ` is the identity. -/
theorem out_inner_eq_id (σ : Equiv.Perm (Fin 3)) :
    (Quotient.mk (OutCategory.conjSetoid outS3 outS3)
      ⟨(MulAut.conj σ).toMonoidHom, (MulAut.conj σ).surjective⟩ : outS3 ⟶ outS3) = 𝟙 outS3 :=
  Quotient.sound (Exists.intro σ⁻¹ (MonoidHom.ext fun x => by simp [mul_assoc]))

/-- Degenerate: `Out(K, 1)` has at most one element. -/
theorem out_hom_trivial_subsingleton (K : OutCategory.{0}) : Subsingleton (K ⟶ outTrivial) :=
  ⟨by
    rintro ⟨f⟩ ⟨g⟩
    exact Quot.sound (Exists.intro 1 (MonoidHom.ext fun _ => Subsingleton.elim _ _))⟩

/-- Non-instance: there is no morphism `C₂ → C₃` in `Out` (no surjection). -/
theorem out_isEmpty_C2_C3 : IsEmpty (outC2 ⟶ outC3) :=
  ⟨by
    rintro ⟨⟨f, hf⟩⟩
    have h : Nat.card C3 ≤ Nat.card C2 := Nat.card_le_card_of_surjective f hf
    rw [card_C2, card_C3] at h
    omega⟩

/-- The representable right `Out`-module `ℤ[Out(−, H)]` takes `K` to `ℤ[Out(K, H)]`. -/
theorem outModule_representable (H K : OutCategory.{0}) :
    ((yoneda.obj H ⋙ AddCommGrpCat.free : OutModule.{0})).obj (op K) =
      AddCommGrpCat.free.obj (K ⟶ H) :=
  rfl

/-- The representable `ℤ[Out(−, C₂)]` vanishes at the trivial group: `Out(1, C₂)` is empty (no
surjection `1 → C₂`), and the free abelian group on the empty set is `0`. -/
theorem outModule_representable_trivial_subsingleton :
    Subsingleton ((yoneda.obj outC2 ⋙ AddCommGrpCat.free : OutModule.{0}).obj (op outTrivial)) := by
  have he : IsEmpty (outTrivial ⟶ outC2) :=
    ⟨by
      rintro ⟨⟨f, hf⟩⟩
      have h : Nat.card C2 ≤ Nat.card PUnit := Nat.card_le_card_of_surjective f hf
      rw [card_C2, Nat.card_unique] at h
      omega⟩
  have h0 : ∀ z : FreeAbelianGroup (outTrivial ⟶ outC2), z = 0 := fun z =>
    FreeAbelianGroup.induction_on z rfl (fun x => he.elim x) (fun _ h => by rw [h, neg_zero])
      (fun _ _ h h' => by rw [h, h', add_zero])
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- The zero endomorphism of `ℤ/2` is a rational isomorphism but not a bijection. -/
theorem rationalIso_zero_zmod_two :
    AddCommGrpCat.rationalIso (0 : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2)) ∧
      ¬ Function.Bijective (0 : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2)).hom := by
  refine ⟨?_, fun h => absurd (h.1 (a₁ := (0 : ZMod 2)) (a₂ := 1) rfl) (by decide)⟩
  show Function.Bijective _
  exact ⟨fun x y _ => (rat_tensor_zmod_two_eq_zero x).trans (rat_tensor_zmod_two_eq_zero y).symm,
    fun y => ⟨0, (rat_tensor_zmod_two_eq_zero _).trans (rat_tensor_zmod_two_eq_zero y).symm⟩⟩

/-- An `F`-equivalence is a rational `F`-equivalence. -/
theorem rationalEquivalence_of_fEquivalence
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0})
    {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) (hf : globalFEquivalence F π f) :
    rationalEquivalence F π f := by
  intro K _ _ hK k
  have := hf K hK k
  show Function.Bijective _
  exact ((asIso ((π K k).map f)).addCommGroupIsoToAddEquiv.toIntLinearEquiv.lTensor ℚ).bijective

/-- Degenerate: for the empty family every morphism is a rational `F`-equivalence. -/
theorem rationalEquivalence_empty
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0})
    {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) :
    rationalEquivalence (fun _ _ _ => False) π f :=
  fun _ _ _ h => h.elim

/-- Degenerate: for the empty family every morphism is an `F`-equivalence. -/
theorem fEquivalence_empty
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0})
    {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) :
    globalFEquivalence (fun _ _ _ => False) π f :=
  fun _ _ _ h => h.elim

/-- The identity of the point spectrum is a rational equivalence for the family of all groups. -/
theorem rationalEquivalence_id_point :
    rationalEquivalence (fun _ _ _ => True) constZ (𝟙 pointSpectrum) := by
  intro K _ _ _ k
  exact rationalEquivalence_of_fEquivalence (fun _ _ _ => True) constZ (𝟙 pointSpectrum)
    (fun _ _ _ _ _ => Functor.map_isIso _ _) K trivial k

/-- `GH^Q_F` is the localization at the rational `F`-equivalences. -/
theorem rationalGlobalHomotopyCategory_isLocalization
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0}) :
    ((rationalEquivalence F π).Q :
      OrthogonalSpectrum.{0} ⥤ RationalGlobalHomotopyCategory F π).IsLocalization
        (rationalEquivalence F π) :=
  inferInstance

/-- `GH^Q_F` inverts the integral `F`-equivalences: an `F`-equivalence becomes an isomorphism
in the localization at the rational `F`-equivalences. -/
theorem rationalGlobalHomotopyCategory_inverts_globalFEquivalence
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0}) :
    (globalFEquivalence F π).IsInvertedBy
      ((rationalEquivalence F π).Q : OrthogonalSpectrum.{0} ⥤ RationalGlobalHomotopyCategory F π) :=
  fun _ _ f hf => (rationalEquivalence F π).Q_inverts f
    (rationalEquivalence_of_fEquivalence F π f hf)

/-- Degenerate: if all homotopy groups vanish, every orthogonal spectrum is rational. -/
theorem isRational_constZero (X : OrthogonalSpectrum.{0}) : IsRational constZero X :=
  fun _ _ _ _ _ _ _ _ => ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
    fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩

/-- Non-instance: if the homotopy groups are `ℤ` (torsion-free, not divisible), no orthogonal
spectrum is rational. -/
theorem not_isRational_constZ (X : OrthogonalSpectrum.{0}) : ¬ IsRational constZ X := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℕ) • a = 1 :=
    (h PUnit inferInstance inferInstance 0 2 two_ne_zero).2 (1 : ℤ)
  rw [nsmul_eq_mul] at ha
  omega

/-- The point spectrum is a rational object of `GH^Fin` when all homotopy groups vanish. -/
theorem rationalFinSubcategory_point :
    rationalFinSubcategory constZero
      ((globalFEquivalence (fun K _ _ => Finite K ∧ DiscreteTopology K) constZero).Q.obj
        pointSpectrum) :=
  ⟨pointSpectrum, isRational_constZero _, ⟨Iso.refl _⟩⟩

/-- Non-instance: with homotopy groups `ℤ`, no object of `GH^Fin` is rational. -/
theorem not_rationalFinSubcategory_constZ
    (Y : (globalFEquivalence (fun K _ _ => Finite K ∧ DiscreteTopology K) constZ).Localization) :
    ¬ rationalFinSubcategory constZ Y :=
  fun ⟨X, hX, _⟩ => not_isRational_constZ X hX

/-- `GH_Q^Fin` is empty when the homotopy groups are `ℤ`. -/
theorem isEmpty_rationalFinGlobalHomotopyCategory_constZ :
    IsEmpty (RationalFinGlobalHomotopyCategory constZ) :=
  ⟨fun Y => not_rationalFinSubcategory_constZ Y.obj Y.property⟩

section EquivariantSH

variable (G : Type) [Group G] [TopologicalSpace G]
  (πG : Subgroup G → ℤ → OrthogonalGSpectrum.{0} G ⥤ AddCommGrpCat.{0})

/-- `G` acts trivially on `X_G`. -/
theorem trivialAction_ρ (g : G) :
    ((trivialAction G).obj pointSpectrum).obj.ρ g = 𝟙 pointSpectrum :=
  rfl

/-- A `π_*`-isomorphism is in particular an underlying (`H = 1`) isomorphism. -/
theorem piStarIso_bot [T1Space G] {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (hf : piStarIso G πG f) (k : ℤ) : IsIso ((πG ⊥ k).map f) :=
  hf ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton) k

/-- Identities are `π_*`-isomorphisms. -/
theorem piStarIso_id (X : OrthogonalGSpectrum.{0} G) : piStarIso G πG (𝟙 X) :=
  fun _ _ _ => Functor.map_isIso _ _

/-- `G-SH` is the localization at the `π_*`-isomorphisms. -/
theorem equivariantStableHomotopyCategory_isLocalization :
    ((piStarIso G πG).Q :
      OrthogonalGSpectrum.{0} G ⥤ EquivariantStableHomotopyCategory G πG).IsLocalization
        (piStarIso G πG) :=
  inferInstance

/-- `U_G^F` is the functor induced by `(−)_G`: it is the lift, and `U_G^F ∘ L = L ∘ (−)_G`. -/
theorem forgetToEquivariant_eq_lift
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (π : ∀ (K : Type) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{0} ⥤ AddCommGrpCat.{0})
    (h : globalFEquivalence F π ≤ (piStarIso G πG).inverseImage (trivialAction G)) :
    forgetToEquivariant F π G πG h = Localization.Construction.lift
      (trivialAction G ⋙ (piStarIso G πG).Q)
      (fun _ _ _ hf => (piStarIso G πG).Q_inverts _ (h _ hf)) ∧
    (globalFEquivalence F π).Q ⋙ forgetToEquivariant F π G πG h =
      trivialAction G ⋙ (piStarIso G πG).Q :=
  ⟨rfl, Localization.Construction.fac _ _⟩

end EquivariantSH

end GlobalBasicSanity

