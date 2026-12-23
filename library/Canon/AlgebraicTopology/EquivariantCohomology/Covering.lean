import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.PathConnected

open CategoryTheory Opposite Set

noncomputable section

universe u v w

def ContAction.of (G : Type v) [Monoid G] [TopologicalSpace G] (Y : Type u) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] : ContAction TopCat.{u} G :=
  ⟨⟨TopCat.of Y, { toFun g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩
                   map_one' := ConcreteCategory.hom_ext _ _ fun y => one_smul G y
                   map_mul' g h := ConcreteCategory.hom_ext _ _ fun y => mul_smul g h y }⟩,
    (Action.isContinuous_def _).2 (continuous_smul : Continuous fun q : G × Y => q.1 • q.2)⟩

structure ClosedGCover (G : Type v) (X : Type u) (ι : Type) [TopologicalSpace X] [SMul G X] where
  set : ι → Set X
  isClosed_set : ∀ i, IsClosed (set i)
  smul_mem : ∀ (g : G) (i : ι) {x : X}, x ∈ set i → g • x ∈ set i
  iUnion_eq : ⋃ i, set i = univ

namespace ClosedGCover

variable {G : Type v} {X : Type u} {ι : Type} [Monoid G] [MulAction G X] [TopologicalSpace X]
  (U : ClosedGCover G X ι)

def inter (σ : Finset ι) : Set X := ⋂ i ∈ σ, U.set i

def nerve : Set (Finset ι) := {σ | σ.Nonempty ∧ (U.inter σ).Nonempty}

variable [Fintype ι]

def face (σ : Finset ι) : Set (ι → ℝ) := {t | t ∈ stdSimplex ℝ ι ∧ Function.support t ⊆ σ}

def realization : Set (ι → ℝ) := ⋃ σ ∈ U.nerve, face σ

def totalSpace : Set (X × (ι → ℝ)) := ⋃ σ ∈ U.nerve, U.inter σ ×ˢ face σ

def skeleton (p : ℤ) : Set (X × (ι → ℝ)) :=
  ⋃ σ ∈ U.nerve, ⋃ (_ : (σ.card : ℤ) ≤ p + 1), U.inter σ ×ˢ face σ

def proj : C(U.totalSpace, X) := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

instance (p : ℤ) : MulAction G (U.skeleton p) where
  smul g w := ⟨(g • w.1.1, w.1.2), by
    have hw := w.2
    simp only [skeleton, mem_iUnion, mem_prod] at hw
    obtain ⟨σ, hσ, hp, hx, ht⟩ := hw
    exact mem_iUnion₂.2 ⟨σ, hσ, mem_iUnion.2 ⟨hp, mem_iInter₂.2 fun i hi =>
      U.smul_mem g i (mem_iInter₂.1 hx i hi), ht⟩⟩⟩
  one_smul w := Subtype.ext (Prod.ext (one_smul G w.1.1) rfl)
  mul_smul g h w := Subtype.ext (Prod.ext (mul_smul g h w.1.1) rfl)

variable [TopologicalSpace G] [ContinuousSMul G X]

instance (p : ℤ) : ContinuousSMul G (U.skeleton p) where
  continuous_smul := ((continuous_fst.smul (continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def skeletonMap (p : ℤ) : ContAction.of G (U.skeleton p) ⟶ ContAction.of G X :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩,
    fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

def cechFiltration {G : Type v} [Monoid G] [TopologicalSpace G]
    (E : (ContAction TopCat.{u} G)ᵒᵖ ⥤ RingCat.{w}) (X : Type u) [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (p : ℕ) : Set (E.obj (op (ContAction.of G X))) :=
  {a | ∃ (n : ℕ) (U : ClosedGCover G X (Fin n)), (E.map (U.skeletonMap ((p : ℤ) - 1)).op).hom a = 0}

end ClosedGCover

def TopologicalSpace.IsAntifilteringCover {X : Type u} [TopologicalSpace X] (𝒰 : Set (Set X)) :
    Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧ DirectedOn (· ⊆ ·) 𝒰

abbrev Set.Collapse {L : Type u} (A : Set L) : Type u := Quotient (α := L ⊕ Unit)
  { r a b := a = b ∨ (a ∈ Sum.inl '' A ∪ {Sum.inr ()} ∧ b ∈ Sum.inl '' A ∪ {Sum.inr ()})
    iseqv := ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩, fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨ha, hb⟩ <;> rcases h₂ with rfl | ⟨hb', hc⟩
        exacts [Or.inl rfl, Or.inr ⟨hb', hc⟩, Or.inr ⟨ha, hb⟩, Or.inr ⟨ha, hc⟩]⟩ }

namespace Set.Collapse

variable {G : Type v} [Monoid G] {L : Type u} [MulAction G L] {A : Set L}

abbrev mulAction (hA : ∀ g : G, MapsTo (g • ·) A A) : MulAction G A.Collapse where
  smul g := Quotient.map' (Sum.map (g • ·) id) fun a b h => h.imp (congrArg _) fun h => by
    have key : ∀ a : L ⊕ Unit, a ∈ Sum.inl '' A ∪ {Sum.inr ()} →
        Sum.map (g • ·) id a ∈ Sum.inl '' A ∪ {Sum.inr ()} := by
      rintro _ (⟨x, hx, rfl⟩ | rfl)
      exacts [Or.inl ⟨_, hA g hx, rfl⟩, Or.inr rfl]
    exact ⟨key _ h.1, key _ h.2⟩
  one_smul := Quotient.ind fun a => Quotient.sound (Or.inl (by
    cases a <;> simp only [Sum.map_inl, Sum.map_inr, one_smul, id_eq]))
  mul_smul g h := Quotient.ind fun a => Quotient.sound (Or.inl (by
    cases a <;> simp only [Sum.map_inl, Sum.map_inr, mul_smul, id_eq]))

end Set.Collapse

namespace MulAction

variable (G : Type v) [Group G] {X : Type u} [MulAction G X]

def orbitTypeSet (X : Type u) [MulAction G X] (H : Subgroup G) : Set X :=
  {x | ∃ g : G, stabilizer G x = H.map (MulAut.conj g).toMonoidHom}

def orbitTypeFiltration {n : ℕ} (H : Fin n → Subgroup G) (j : ℕ) : Set X :=
  {x | ∃ i : Fin n, (i : ℕ) < j ∧ x ∈ orbitTypeSet G X (H i)}

variable [TopologicalSpace X]

def IsOrbitTypeComponent (M : Set (orbitRel.Quotient G X)) : Prop :=
  ∃ (H : Subgroup G) (x : X), x ∈ orbitTypeSet G X H ∧ M =
    pathComponentIn (Quotient.mk (orbitRel G X) '' orbitTypeSet G X H)
      (Quotient.mk (orbitRel G X) x)

def orbitTypeSubquotient (M : Set (orbitRel.Quotient G X)) : TopCat.{u} :=
  TopCat.of ({y : closure (Quotient.mk (orbitRel G X) ⁻¹' M) |
    Quotient.mk (orbitRel G X) y.1 ∉ M} : Set _).Collapse

variable {G} [ContinuousConstSMul G X] (M : Set (orbitRel.Quotient G X))

instance : MulAction G (closure (Quotient.mk (orbitRel G X) ⁻¹' M)) where
  smul g y := ⟨g • y.1, map_mem_closure (continuous_const_smul g) y.2 fun x (hx : _ ∈ M) =>
    show Quotient.mk (orbitRel G X) (g • x) ∈ M from
      (Quotient.sound (orbitRel_apply.2 (mem_orbit x g)) : Quotient.mk _ (g • x) = _) ▸ hx⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

instance : ContinuousConstSMul G (closure (Quotient.mk (orbitRel G X) ⁻¹' M)) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

end MulAction

theorem Set.Collapse.continuousConstSMul {G : Type v} [Monoid G] {L : Type u} [MulAction G L]
    {A : Set L} [TopologicalSpace L] [ContinuousConstSMul G L]
    (hA : ∀ g : G, MapsTo (g • ·) A A) :
    letI := Set.Collapse.mulAction hA; ContinuousConstSMul G A.Collapse :=
  letI := Set.Collapse.mulAction hA
  ⟨fun g => ((continuous_const_smul g).sumMap continuous_id).quotient_map' _⟩

namespace MulAction

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] (M : Set (orbitRel.Quotient G X))

private theorem mapsTo_smul_orbitTypeBoundary (g : G) :
    MapsTo (g • ·) {y : closure (Quotient.mk (orbitRel G X) ⁻¹' M) |
      Quotient.mk (orbitRel G X) y.1 ∉ M} {y | Quotient.mk (orbitRel G X) y.1 ∉ M} :=
  fun y (hy : _ ∉ M) => show Quotient.mk (orbitRel G X) (g • y.1) ∉ M from
    (Quotient.sound (orbitRel_apply.2 (mem_orbit y.1 g)) :
      Quotient.mk (orbitRel G X) (g • y.1) = _) ▸ hy

instance : MulAction G (orbitTypeSubquotient G M) :=
  Set.Collapse.mulAction (mapsTo_smul_orbitTypeBoundary M)

instance : ContinuousConstSMul G (orbitTypeSubquotient G M) :=
  Set.Collapse.continuousConstSMul (mapsTo_smul_orbitTypeBoundary M)

end MulAction

def TopCat.eulerChar (K : TopCat.{0}) : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) fun n =>
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj K

def MulAction.internalEulerChar (Γ : Type) [Group Γ] {F : Type} [MulAction Γ F] [TopologicalSpace F]
    (M : Set (orbitRel.Quotient Γ F)) : ℤ :=
  TopCat.eulerChar (TopCat.of ({y : closure M | y.1 ∉ M} : Set _).Collapse) - 1
