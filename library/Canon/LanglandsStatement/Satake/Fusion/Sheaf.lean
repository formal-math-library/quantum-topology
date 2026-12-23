import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.LanglandsSatake.Torus.FusionProduct
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The fusion product as a sheaf

Let `T` be a torus over `k` and `X` a smooth connected curve.  The fusion product of two objects of
the Satake category of `T` is a sheaf on the rational points of the Beilinson–Drinfeld Grassmannian
`Gr_{T,X²}`.  The involution `Δ(σ)` which exchanges the two points of `X` takes the fusion product
of `A` and `B` to that of `B` and `A`.

## Main definitions

* `LanglandsStatement.fusionProduct`: the fusion product of two objects.
* `LanglandsStatement.fusionProductExchange`: the exchange of the factors of a fusion product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace LanglandsStatement

open scoped Classical
open LanglandsSatake.Torus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left]

/-- The sections of the fusion product of `A` and `B` over an open set, as functions on it. -/
def fusionSections (A B : TorusSatakeCat k M) (V : Opens (PairPoint M X)) :
    Submodule k (V → pairCohomology A B) where
  carrier := {s | IsFusionProductSection A B (Function.extend Subtype.val s 0) V}
  add_mem' {s t} hs ht := by
    simpa [← Function.extend_add] using hs.add ht
  zero_mem' y _ := ⟨0, .of_forall fun z => by rw [DFinsupp.filter_zero, Function.extend_zero]; rfl⟩
  smul_mem' r s hs := by
    simpa [← Function.extend_smul] using hs.smul r

variable {X} in
/-- The restriction of a section to a smaller open set. -/
theorem restrict_mem_fusionSections {A B : TorusSatakeCat k M} {V W : Opens (PairPoint M X)}
    (h : V ≤ W) {s : W → pairCohomology A B} (hs : s ∈ fusionSections X A B W) :
    (fun y : V => s ⟨y, h y.2⟩) ∈ fusionSections X A B V :=
  IsFusionProductSection.congr hs V.isOpen h fun y hy =>
    (Subtype.val_injective.extend_apply s 0 ⟨y, h hy⟩).trans
      (Subtype.val_injective.extend_apply (fun y : V => s ⟨y, h y.2⟩) 0 ⟨y, hy⟩).symm

variable {X} in
/-- A function which is a section near each point is one. -/
theorem mem_fusionSections_of_local {A B : TorusSatakeCat k M} {V : Opens (PairPoint M X)}
    {s : V → pairCohomology A B} (hs : ∀ y : V, ∃ (W : Opens (PairPoint M X)) (h : W ≤ V),
      y.1 ∈ W ∧ (fun y : W => s ⟨y, h y.2⟩) ∈ fusionSections X A B W) :
    s ∈ fusionSections X A B V := fun y hy => by
  obtain ⟨W, i, hW, h⟩ := hs ⟨y, hy⟩
  refine (h y hW).imp fun v hv => ?_
  filter_upwards [hv, W.isOpen.mem_nhds hW] with z hz hzW
  rw [← hz]
  exact (Subtype.val_injective.extend_apply s 0 ⟨z, i hzW⟩).trans
    (Subtype.val_injective.extend_apply (fun y : W => s ⟨y, i y.2⟩) 0 ⟨z, hzW⟩).symm

/-- To be a section of the fusion product is a local condition. -/
def fusionPredicate (A B : TorusSatakeCat k M) :
    TopCat.LocalPredicate fun _ : TopCat.of (PairPoint M X) => pairCohomology A B where
  pred {V} s := s ∈ fusionSections X A B V
  res i _ hs := restrict_mem_fusionSections i.le hs
  locality _ hs := mem_fusionSections_of_local fun y =>
    (hs y).imp fun _ ⟨hW, i, h⟩ => ⟨i.le, hW, h⟩

/-- The presheaf of the sections of the fusion product. -/
def fusionPresheaf (A B : TorusSatakeCat k M) :
    TopCat.Presheaf (ModuleCat.{u + 1} k) (TopCat.of (PairPoint M X)) where
  obj V := ModuleCat.of k (fusionSections X A B V.unop)
  map i := ModuleCat.ofHom
    { toFun := fun s => ⟨fun y => s.1 ⟨y, i.unop.le y.2⟩, restrict_mem_fusionSections i.unop.le s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The **fusion product** of two objects `A` and `B` of the Satake category of a torus, given as
the sheaf of its horizontal sections: the D-module on the Beilinson–Drinfeld Grassmannian
`Gr_{T,X²}` which extends their exterior product from the pairs of different points of `X`.  In
characteristic zero it is isomorphic to the sheaf of solutions, that is, of maps to the structure
sheaf, of the intermediate extension `j_!*` of this exterior product
(`LanglandsStatement.nonempty_mapsPresheaf_iso_fusionProduct`), which exists and is unique
(`LanglandsStatement.exists_isIntermediateExtensionFrom_isExteriorProduct`,
`LanglandsStatement.nonempty_iso_of_isExteriorProduct`).

See more: beilinson-drinfeld-hitchin p.208, zhu-intro-affine-grassmannians p.72, zhu-intro-affine-grassmannians p.74
Convention: `A` and `B` stand for their D-modules on `Gr_{T,X}`. The sheaf is one of vector spaces on the rational points of `Gr_{T,X²}` with the Zariski topology, with no shift; a section is a family of vectors in `H^*(A) ⊗ H^*(B)`. -/
def fusionProduct (A B : TorusSatakeCat k M) :
    TopCat.Sheaf (ModuleCat.{u + 1} k) (TopCat.of (PairPoint M X)) :=
  have : Limits.HasLimits (ModuleCat.{u + 1} k) := ModuleCat.hasLimits
  ⟨fusionPresheaf X A B, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).2
    (TopCat.Presheaf.isSheaf_of_iso (F := (TopCat.subsheafToTypes (fusionPredicate X A B)).obj)
      (NatIso.ofComponents fun _ => Iso.refl _)
      (TopCat.subsheafToTypes (fusionPredicate X A B)).property)⟩

variable {X} in
/-- The value at a point of a section of the fusion product. -/
def fusionValue {A B : TorusSatakeCat k M} {V : Opens (PairPoint M X)}
    (s : (fusionProduct X A B).obj.obj (op V)) (y : V) : pairCohomology A B :=
  (show fusionSections X A B V from s).1 y

variable (M) in
/-- The involution `Δ(σ)` on the rational points of `Gr_{T,X²}`. -/
def exchangePoints : TopCat.of (PairPoint M X) ⟶ TopCat.of (PairPoint M X) :=
  TopCat.ofHom ⟨PairPoint.exchange, PairPoint.continuous_exchange⟩

variable {X} in
/-- The exchange of the factors of a section over the inverse image of an open set. -/
theorem exchange_mem_fusionSections {A B : TorusSatakeCat k M} {V W : Opens (PairPoint M X)}
    (h : ∀ y, y ∈ V ↔ y.exchange ∈ W) {s : W → pairCohomology A B}
    (hs : s ∈ fusionSections X A B W) :
    (fun y : V => exchangeFactors A B (s ⟨y.1.exchange, (h y).1 y.2⟩)) ∈
      fusionSections X B A V :=
  IsFusionProductSection.congr hs.exchange V.isOpen (fun y hy => (h y).1 hy) fun y hy =>
    (congrArg _ (Subtype.val_injective.extend_apply s 0 ⟨_, (h y).1 hy⟩)).trans
      (Subtype.val_injective.extend_apply
        (fun y : V => exchangeFactors A B (s ⟨y.1.exchange, (h y).1 y.2⟩)) 0 ⟨y, hy⟩).symm

/-- The exchange of the factors of the sections over an open set. -/
def fusionSectionsExchange (A B : TorusSatakeCat k M) (V : Opens (PairPoint M X)) :
    fusionSections X A B ((Opens.map (exchangePoints M X)).obj V) ≃ₗ[k] fusionSections X B A V :=
  have h (y : PairPoint M X) : y ∈ V ↔ y.exchange ∈ (Opens.map (exchangePoints M X)).obj V := by
    rw [Opens.mem_map]
    exact .of_eq (congrArg (· ∈ V) y.exchange_exchange.symm)
  { toFun := fun s => ⟨fun y => exchangeFactors A B (s.1 ⟨y.1.exchange, (h y).1 y.2⟩),
      exchange_mem_fusionSections h s.2⟩
    invFun := fun s => ⟨fun y => exchangeFactors B A (s.1 ⟨y.1.exchange, y.2⟩),
      exchange_mem_fusionSections (fun _ => .rfl) s.2⟩
    map_add' := fun s t => Subtype.ext (funext fun y => map_add _ _ _)
    map_smul' := fun r s => Subtype.ext (funext fun y => (exchangeFactors A B).map_smul r _)
    left_inv := fun s => Subtype.ext (funext fun y => by simp)
    right_inv := fun s => Subtype.ext (funext fun y => by simp) }

/-- The **exchange of the factors** of a fusion product: the isomorphism of the inverse image of the
fusion product of `A` and `B` under the involution `Δ(σ)` of `Gr_{T,X²}` with the fusion product of
`B` and `A`.  It takes a section `s` to the section `y ↦ τ (s (Δ(σ) y))`, for the exchange
`τ : v ⊗ w ↦ w ⊗ v`.

See more: zhu-intro-affine-grassmannians p.74
Convention: the inverse image under the involution `Δ(σ)` is its direct image, and is written so. Cohomology has degree zero, so no sign enters. -/
def fusionProductExchange (A B : TorusSatakeCat k M) :
    (TopCat.Sheaf.pushforward _ (exchangePoints M X)).obj (fusionProduct X A B) ≅
      fusionProduct X B A :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun V => (fusionSectionsExchange X A B V.unop).toModuleIso) fun _ => rfl)

end LanglandsStatement

end
