import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.HomotopyValues
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction

/-!
# The linear families of an integral transform in homotopy categories

Let `T` be a family of maps of `B`, as tensored over `A`, into a symmetric monoidal
infinity-category `E`, as tensored over `A`, indexed by the objects `K` of `E`, with operations
from a family of entries to a marked object `ψ b`, to the kernel and to the value.  Then in the
homotopy category of `E` the value at `b` and `K` over `[0]` is `ψ b ⊗ K`, naturally, and at an
object over `[1]` the action on the value is that on `ψ b` followed by the associator.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `InfinityCat.transformFamily.Operations`: the operations of a family.
* `InfinityCat.transformFamily.Operations.valueIso`: the value over `[0]`.
* `InfinityCat.transformFamily.Operations.valueIso_natural`: it is natural.
* `InfinityCat.transformFamily.Operations.valueIso_face`: the two faces of an object over `[1]`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory leftModuleOfFunctor

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {E : SymmetricMonoidalInfinityCategory.{u}} {g : A ⟶ associativeMonoidalTotal E.proj}

/-- The face law without its identities. -/
private theorem whisker_of_face {M : Type*} [Category M] [MonoidalCategory M]
    {X Y W Z V U : M} {φ : X ⟶ Y} {e : Y ⟶ W} {ω : W ⟶ V} {φ' : X ⟶ Z}
    {μ : Z ⟶ U} {α : U ⟶ V}
    {η : V ⟶ V}
    (h : 𝟙 X ≫ (φ ≫ e) ≫ ω = 𝟙 X ≫ φ' ≫ μ ≫ α ≫ η) (hη : η = 𝟙 V) :
    φ ≫ e ≫ ω = φ' ≫ μ ≫ α := by
  subst hη
  simpa using h

/-- Identities written as `eqToHom` drop out. -/
private theorem strip_eqToHom {M : Type*} [Category M] {s X Y Z Z' : M} {l : s ⟶ X} {h₀ : X = X}
    {m : X ⟶ Z} {h : Z = Z'} {r : s ⟶ Y} {h₁ : Y = Y} {n : Y ⟶ Z'}
    (e : (l ≫ eqToHom h₀ ≫ m) ≫ eqToHom h = r ≫ eqToHom h₁ ≫ n) :
    (l ≫ m) ≫ eqToHom h = r ≫ n := by
  simpa using e

/-- A comparison of identities cancels against its inverse. -/
private theorem comp_eqToHom_cancel {M : Type*} [Category M] {s Z Z' : M} {x : s ⟶ Z}
    {y : s ⟶ Z'} {h : Z = Z'} {h' : Z' = Z} (e : x ≫ eqToHom h = y) : y ≫ eqToHom h' = x := by
  subst h e
  simp

namespace transformFamily

/-- The objects of `B`, as tensored over `A`, with a kernel. -/
noncomputable abbrev Domain (qB : B ⟶ NDelta.{u} 1) (f : A ⟶ B)
    (E : SymmetricMonoidalInfinityCategory.{u}) : SSet.{u} :=
  leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})

/-- The marked family of a map to `E`, as tensored over `A`. -/
noncomputable abbrev markedFamily {X : SSet.{u}}
    (T : X ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g) : X ⟶ E.total :=
  T ≫ source (associativeMonoidal E.proj) g ≫ pullback.fst E.proj (NDelta.cut 1)

/-- An edge and an edge of kernels, as an edge of the domain. -/
noncomputable def pairEdge {a b : (leftModuleOfFunctor qB f) _⦋0⦌}
    {K K' : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (k : Edge K K') :
    Edge (X := Domain qB f E) (show (Domain qB f E) _⦋0⦌ from (a, K))
      (show (Domain qB f E) _⦋0⦌ from (b, K')) :=
  Edge.mk (show (Domain qB f E) _⦋1⦌ from (e.edge, k.edge)) (Prod.ext e.src_eq k.src_eq)
    (Prod.ext e.tgt_eq k.tgt_eq)

/-- The kernel of an object of the domain. -/
noncomputable abbrev kernelFamily (qB : B ⟶ NDelta.{u} 1) (f : A ⟶ B)
    (E : SymmetricMonoidalInfinityCategory.{u}) : Domain qB f E ⟶ E.total :=
  snd _ _ ≫ associativeUnderlying E.proj ≫ (underlying E.proj).ι

/-- Operations from a family of entries to the marked object of `ψ`, the kernel and the marked
object of `T`, with their laws. -/
structure Operations (p : A ⟶ NDelta.{u} 1)
    (ψ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g)
    (T : Domain qB f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g) where
  /-- The family of all entries. -/
  family : Domain qB f E ⟶ E.total
  /-- The operations to the marked object. -/
  toMarked : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map (markedFamily (fst _ _ ≫ ψ)))
  /-- The operations to the kernel. -/
  toKernel : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map (kernelFamily qB f E))
  /-- The operations to the value. -/
  toValue : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map (markedFamily T))
  isUniversal_toMarked : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toMarked.app x)
  isUniversal_toKernel : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toKernel.app x)
  isUniversal_toValue : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toValue.app x)
  isHomLift_toMarked : ∀ (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌),
    (homotopyIndex E.proj).IsHomLift (FinPtd.rho.{u} 2 0)
      (toMarked.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
  isHomLift_toKernel : ∀ (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌),
    (homotopyIndex E.proj).IsHomLift (FinPtd.rho.{u} 2 1)
      (toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
  isHomLift_toValue : ∀ (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌),
    (homotopyIndex E.proj).IsHomLift (FinPtd.fold.{u} 2)
      (toValue.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
  toMarked_entry : ∀ (y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
    (a : (fibre (toAlgebra (associativeMonoidal E.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) (_ : a.1 = ψ.app _ y.1)
    (b : (fibre (toAlgebra (associativeMonoidal E.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) (_ : b.1 = T.app _ (y.1, K)),
    ∃ h₀ h₁ h, (toMarked.app (HomotopyCategory.mk
          (V := (truncation 2).obj (Domain qB f E)) (y.1, K)) ≫ eqToHom h₀ ≫
        edgeClass E ((entryEdge a).map (pullback.fst E.proj (NDelta.cut 1)))) ≫ eqToHom h =
      toValue.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (y.1, K)) ≫
        eqToHom h₁ ≫ edgeClass E ((entryEdge b).map (pullback.fst E.proj (NDelta.cut 1)))

namespace Operations

variable {ψ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
  {T : Domain qB f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
  (O : Operations p ψ T)
  (hψ : ψ ≫ toAlgebra (associativeMonoidal E.proj) g = toAlgebra qB f)
  (hT : T ≫ toAlgebra (associativeMonoidal E.proj) g = fst _ _ ≫ toAlgebra qB f)
  (hg : IsMonoidalFunctor p (associativeMonoidal E.proj) g)

include hT in
theorem app_mem {n : ℕ} (y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌) :
    T.app _ (y.1, K) ∈ (fibre (toAlgebra (associativeMonoidal E.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ : Domain qB f E ⟶ A =>
    p.app _ (φ.app _ (show (Domain qB f E) _⦋0⦌ from (y.1, K)))) hT).trans
      ((vertex_mem_fibre_iff _ _ _).1 y.2))

/-- The value at an object over `[n]` and a kernel. -/
noncomputable abbrev valueAt {n : ℕ}
    (y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌) :
    (fibre (toAlgebra (associativeMonoidal E.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌ :=
  ⟨T.app _ (y.1, K), app_mem hT y K⟩

/-- The values over `[0]`. -/
noncomputable abbrev valueMap :
    (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
        (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) g) :=
  Subcomplex.lift ((tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫ T) (range_le_fibre _ _ _ (by
    rw [Category.assoc, reassoc_of% hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))

/-- An edge over `[0]` and one of kernels, as an edge of the source of the values. -/
noncomputable abbrev zeroEdge
    {v v' : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌}
    {K K' : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    (w : Edge v v') (k : Edge K K') :
    Edge (X := ((tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))) (v, K) (v', K') :=
  Edge.mk (show ((tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})) _⦋1⦌ from (w.edge, k.edge))
    (Prod.ext w.src_eq k.src_eq) (Prod.ext w.tgt_eq k.tgt_eq)

/-- A face pair at a kernel, carried to the values. -/
noncomputable def valueFaces
    {y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌}
    (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
    (hTc : ∀ e, IsCoCartesianEdge (toAlgebra qB f ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal E.proj) g ≫ p)
        (T.app _ (show (Domain qB f E) _⦋1⦌ from (e, (Edge.id K).edge))))
    (F : FacePair (toAlgebra qB f ≫ p) y v₀ v₁) :
    FacePair (toAlgebra (associativeMonoidal E.proj) g ≫ p) (valueAt hT y K) (valueAt hT v₀ K)
      (valueAt hT v₁ K) where
  face₀ := (pairEdge F.face₀ (Edge.id K)).map T
  face₁ := (pairEdge F.face₁ (Edge.id K)).map T
  app_face₀ := (congrArg (fun φ : Domain qB f E ⟶ A =>
    p.app _ (φ.app _ (pairEdge F.face₀ (Edge.id K)).edge)) hT).trans F.app_face₀
  app_face₁ := (congrArg (fun φ : Domain qB f E ⟶ A =>
    p.app _ (φ.app _ (pairEdge F.face₁ (Edge.id K)).edge)) hT).trans F.app_face₁
  isCoCartesian_face₀ := hTc _ F.isCoCartesian_face₀
  isCoCartesian_face₁ := hTc _ F.isCoCartesian_face₁

include hψ in
theorem marked_comp :
    ψ ≫ toAlgebra (associativeMonoidal E.proj) g ≫ p = toAlgebra qB f ≫ p := by
  rw [reassoc_of% hψ]

variable (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
  (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)

/-- The marked object of `ψ` at an object over `[0]`. -/
noncomputable abbrev markedColour : Colours (isOperatorCategory_homotopyIndex E) :=
  (markedColours hg.1).obj
    (HomotopyCategory.mk ((fibreMap ψ (marked_comp hψ) _).app _ v))

/-- The value at an object over `[0]` and a kernel. -/
noncomputable abbrev valueColour : Colours (isOperatorCategory_homotopyIndex E) :=
  (markedColours hg.1).obj
    (HomotopyCategory.mk (valueAt hT v K))

include O in
theorem disjoint_toMarked_toKernel :
    Disjoint (selection (x := markedColour hψ hg v)
        (O.toMarked.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K))))
      (selection (x := (assocColours E).obj (HomotopyCategory.mk K))
        (O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K))))
      := by
  rw [selection_of_isHomLift (x := markedColour hψ hg v) _ (O.isHomLift_toMarked v K),
    selection_of_isHomLift (x := (assocColours E).obj (HomotopyCategory.mk K)) _
      (O.isHomLift_toKernel v K)]
  exact (disjoint_rho (i := (0 : Fin 2)) (j := 1) (by decide)).comp _

/-- The value over `[0]` is the tensor product of the marked object and the kernel. -/
noncomputable def valueIso :
    valueColour hT hg v K ≅
      markedColour hψ hg v ⊗ (assocColours E).obj (HomotopyCategory.mk K) :=
  descIso (x := valueColour hT hg v K)
    (O.isUniversal_toValue (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
    (isUniversalArrow_combine (isOperatorCategory_homotopyIndex E)
      (disjoint_toMarked_toKernel O hψ hg v K) (O.isUniversal_toMarked _)
      (O.isUniversal_toKernel _))
    (by
      refine Eq.trans ?_ (selection_combine (isOperatorCategory_homotopyIndex E) _ _ _).symm
      rw [selection_of_isHomLift (x := valueColour hT hg v K)
          (O.toValue.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
          (O.isHomLift_toValue v K),
        selection_of_isHomLift (x := markedColour hψ hg v) _ (O.isHomLift_toMarked v K),
        selection_of_isHomLift (x := (assocColours E).obj (HomotopyCategory.mk K)) _
          (O.isHomLift_toKernel v K), ← comp_union, ← fold_two])

theorem toValue_valueIso :
    O.toValue.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)) ≫
        (valueIso O hψ hT hg v K).hom.1 =
      combine (isOperatorCategory_homotopyIndex E) (x := markedColour hψ hg v)
        (y := (assocColours E).obj (HomotopyCategory.mk K))
        (O.toMarked.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
        (O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
        (disjoint_toMarked_toKernel O hψ hg v K) := by
  rw [valueIso]
  exact fac_descIso (P := homotopyIndex E.proj) (x := valueColour hT hg v K)

/-- An edge to an object over `[0]` and a kernel, then the operations to the two factors: the
operation to their tensor product through the value. -/
theorem toValue_map_valueIso {x : (Domain qB f E) _⦋0⦌}
    (e : Edge x (show (Domain qB f E) _⦋0⦌ from (v.1, K))) :
    ∃ H, O.toValue.app (HomotopyCategory.mk x) ≫
        (mapHomotopyCategory ((truncation 2).map (markedFamily T))).map
          (HomotopyCategory.homMk e.toTruncated) ≫ (valueIso O hψ hT hg v K).hom.1 =
      combine (isOperatorCategory_homotopyIndex E) (x := markedColour hψ hg v)
        (y := (assocColours E).obj (HomotopyCategory.mk K))
        ((mapHomotopyCategory ((truncation 2).map O.family)).map
            (HomotopyCategory.homMk e.toTruncated) ≫
          O.toMarked.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
        ((mapHomotopyCategory ((truncation 2).map O.family)).map
            (HomotopyCategory.homMk e.toTruncated) ≫
          O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)))
        H := by
  have hn := O.toValue.naturality (HomotopyCategory.homMk e.toTruncated)
  exact ⟨_, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toValue_valueIso O hψ hT hg v K)).trans
      (comp_combine (isOperatorCategory_homotopyIndex E) _ _ _ _))))⟩

variable {v K}

/-- The value over `[0]` is natural in the object and in the kernel. -/
theorem valueIso_natural {v' : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌}
    {K' : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    (w : Edge v v') (k : Edge K K') :
    (markedColours hg.1).map
          (HomotopyCategory.homMk ((zeroEdge w k).map (valueMap hT)).toTruncated) ≫
        (valueIso O hψ hT hg v' K').hom =
      (valueIso O hψ hT hg v K).hom ≫
        ((markedColours hg.1).map
            (HomotopyCategory.homMk (w.map (fibreMap ψ (marked_comp hψ) _)).toTruncated) ⊗ₘ
          (assocColours E).map (HomotopyCategory.homMk k.toTruncated)) := by
  refine colourHom_ext (f := O.toValue.app (HomotopyCategory.mk
    (V := (truncation 2).obj (Domain qB f E)) (v.1, K))) (O.isUniversal_toValue _) ?_
  let e := pairEdge (w.map (tensoredUnderlying p (toAlgebra qB f)).ι) k
  obtain ⟨H, hH⟩ := toValue_map_valueIso O hψ hT hg v' K' e
  refine hH.trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (toValue_valueIso O hψ hT hg v K)).symm.trans
    (Category.assoc _ _ _))
  refine Eq.trans ?_ (combine_tensorMap (isOperatorCategory_homotopyIndex E)
    (x := markedColour hψ hg v) (x' := markedColour hψ hg v')
    (y := (assocColours E).obj (HomotopyCategory.mk K))
    (y' := (assocColours E).obj (HomotopyCategory.mk K'))
    _ _ (disjoint_toMarked_toKernel O hψ hg v K) _ _).symm
  exact combine_congr _ (O.toMarked.naturality (HomotopyCategory.homMk e.toTruncated))
    (O.toKernel.naturality (HomotopyCategory.homMk e.toTruncated)) _

/-- An operation to the marked object of an object over `[1]`, followed by the action: the
combination of the operations through the entry and through the first face. -/
theorem comp_actionIso (hp : IsCoCartesianFibration p)
    {y : (fibre (toAlgebra (associativeMonoidal E.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) g) : SSet.{u}) _⦋0⦌}
    (F : FacePair (toAlgebra (associativeMonoidal E.proj) g ≫ p) y v₀ v₁)
    {s : ((truncation 2).obj E.total).HomotopyCategory}
    (o : s ⟶ HomotopyCategory.mk (V := (truncation 2).obj E.total)
      ((pullback.fst E.proj (NDelta.cut 1)).app _
        ((source (associativeMonoidal E.proj) g).app _ y.1))) :
    ∃ H, (o ≫ opClass E (a := (associativeUnderlying E.proj).app _
        ((fibreSource hg.1 0).app _ v₁)) ((F.face₁.map (source (associativeMonoidal E.proj) g)).map
          (pullback.fst E.proj (NDelta.cut 1)))) ≫ (actionIso hg hp F).hom.1 =
      combine (isOperatorCategory_homotopyIndex E)
        (x := (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ y)))
        (y := (markedColours hg.1).obj (HomotopyCategory.mk v₀))
        (o ≫ edgeClass E ((entryEdge y).map (pullback.fst E.proj (NDelta.cut 1))))
        (o ≫ edgeClass E ((F.face₀.map (source (associativeMonoidal E.proj) g)).map
          (pullback.fst E.proj (NDelta.cut 1)))) H :=
  ⟨_, (Category.assoc _ _ _).trans ((congrArg (o ≫ ·) (opClass_tripleIso
    (a := (associativeUnderlying E.proj).app _
      ((fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y)))
    (b := (associativeUnderlying E.proj).app _ ((fibreSource hg.1 0).app _ v₀))
    (w := (associativeUnderlying E.proj).app _ ((fibreSource hg.1 0).app _ v₁))
    (isTensorTriple hg hp F))).trans (comp_combine (isOperatorCategory_homotopyIndex E) o _ _ _))⟩

include O in
/-- The operation to the kernel ignores a move that keeps the kernel. -/
theorem map_family_toKernel {a : (leftModuleOfFunctor qB f) _⦋0⦌} (e : Edge a v.1) :
    (mapHomotopyCategory ((truncation 2).map O.family)).map
        (HomotopyCategory.homMk (pairEdge e (Edge.id K)).toTruncated) ≫
      O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (v.1, K)) =
      O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (a, K)) := by
  refine (O.toKernel.naturality (HomotopyCategory.homMk
    (pairEdge e (Edge.id K)).toTruncated)).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  refine Eq.trans (congrArg (fun z : Edge _ _ => HomotopyCategory.homMk z.toTruncated) (Edge.ext
    (e := (pairEdge e (Edge.id K)).map (kernelFamily qB f E))
    (e' := Edge.id ((associativeUnderlying E.proj ≫ (underlying E.proj).ι).app _ K)) ?_))
    (HomotopyCategory.homMk_id _)
  exact congrArg Edge.edge (Edge.map_id _ (associativeUnderlying E.proj ≫ (underlying E.proj).ι))

/-- An edge to an object over `[0]`, read in the values, and then the value's isomorphism: the
combination of the operations to the marked object and to the unmoved kernel. -/
theorem toValue_edgeClass_valueIso
    {y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (e : Edge y.1 v.1) :
    ∃ H, (O.toValue.app
          (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (y.1, K)) ≫
        opClass E (a := (associativeUnderlying E.proj).app _
          ((fibreSource hg.1 0).app _ (valueAt hT v K)))
          ((((pairEdge e (Edge.id K)).map T).map (source (associativeMonoidal E.proj) g)).map
            (pullback.fst E.proj (NDelta.cut 1)))) ≫ (valueIso O hψ hT hg v K).hom.1 =
      combine (isOperatorCategory_homotopyIndex E) (x := markedColour hψ hg v)
        (y := (assocColours E).obj (HomotopyCategory.mk K))
        (O.toMarked.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (y.1, K)) ≫
          opClass E (a := (associativeUnderlying E.proj).app _
            ((fibreSource hg.1 0).app _ ((fibreMap ψ (marked_comp hψ) _).app _ v)))
            (((e.map ψ).map (source (associativeMonoidal E.proj) g)).map
              (pullback.fst E.proj (NDelta.cut 1))))
        (O.toKernel.app (HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E)) (y.1, K)))
        H := by
  obtain ⟨H, h⟩ := toValue_map_valueIso O hψ hT hg v K (pairEdge e (Edge.id K))
  exact ⟨_, (Category.assoc _ _ _).trans (h.trans (combine_congr _
    (O.toMarked.naturality (HomotopyCategory.homMk (pairEdge e (Edge.id K)).toTruncated))
    (map_family_toKernel O e) _))⟩

/-- **The action on the value.** At an object over `[1]`, the action on the value is the action
on the marked object, tensored with the kernel, followed by the associator. -/
theorem valueIso_face (hp : IsCoCartesianFibration p)
    (hTc : ∀ e, IsCoCartesianEdge (toAlgebra qB f ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal E.proj) g ≫ p)
        (T.app _ (show (Domain qB f E) _⦋1⦌ from (e, (Edge.id K).edge))))
    (hψc : ∀ e, IsCoCartesianEdge (toAlgebra qB f ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal E.proj) g ≫ p) (ψ.app _ e))
    {y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌}
    (F : FacePair (toAlgebra qB f ≫ p) y v₀ v₁) :
    ∃ h, (actionIso hg hp (valueFaces hT K hTc F)).hom ≫
        eqToHom h ▷ valueColour hT hg v₀ K ≫ _ ◁ (valueIso O hψ hT hg v₀ K).hom =
      (valueIso O hψ hT hg v₁ K).hom ≫
        (actionIso hg hp (F.map ψ (marked_comp hψ) hψc)).hom ▷
          (assocColours E).obj (HomotopyCategory.mk K) ≫ (α_ _ _ _).hom := by
  let P := isOperatorCategory_homotopyIndex E
  let pt := HomotopyCategory.mk (V := (truncation 2).obj (Domain qB f E))
    (show (Domain qB f E) _⦋0⦌ from (y.1, K))
  let a := (fibreMap ψ (marked_comp hψ) _).app _ y
  let b := valueAt hT y K
  let e₀ := pairEdge F.face₀ (Edge.id K)
  let e₁ := pairEdge F.face₁ (Edge.id K)
  have hab : (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ b)) =
      (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ a)) :=
    congrArg (fun z => (entryColours hg.1).obj (HomotopyCategory.mk z))
      (Subtype.ext ((congrArg (fun φ : Domain qB f E ⟶ A => φ.app _
        (show (Domain qB f E) _⦋0⦌ from (y.1, K))) hT).trans
        (congrArg (fun φ : leftModuleOfFunctor qB f ⟶ A => φ.app _ y.1) hψ).symm))
  refine ⟨hab, ?_⟩
  obtain ⟨h₀, h₁, h, hentry⟩ := O.toMarked_entry y K a rfl b rfl
  have hentry' := strip_eqToHom hentry
  let oba := O.toMarked.app pt ≫ opClass E (a := (associativeUnderlying E.proj).app _
    ((fibreSource hg.1 0).app _ ((fibreMap ψ (marked_comp hψ) _).app _ v₁)))
    (((F.face₁.map ψ).map (source (associativeMonoidal E.proj) g)).map
      (pullback.fst E.proj (NDelta.cut 1)))
  let oac := O.toValue.app pt ≫ opClass E (a := (associativeUnderlying E.proj).app _
    ((fibreSource hg.1 0).app _ (valueAt hT v₀ K)))
    ((((pairEdge F.face₀ (Edge.id K)).map T).map (source (associativeMonoidal E.proj) g)).map
      (pullback.fst E.proj (NDelta.cut 1)))
  obtain ⟨H₀, hv₀⟩ := toValue_edgeClass_valueIso O hψ hT hg (v := v₀) (K := K) F.face₀
  obtain ⟨H₁, hv₁⟩ := toValue_edgeClass_valueIso O hψ hT hg (v := v₁) (K := K) F.face₁
  obtain ⟨HT, hT'⟩ := comp_actionIso hg hp (valueFaces hT K hTc F) (O.toValue.app pt)
  obtain ⟨Hψ, hψ'⟩ := comp_actionIso hg hp (F.map ψ (marked_comp hψ) hψc) (O.toMarked.app pt)
  let X := valueColour hT hg v₁ K
  have ho : IsUniversalArrow (homotopyIndex E.proj) (O.toValue.app pt ≫
      opClass E (a := (associativeUnderlying E.proj).app _ ((fibreSource hg.1 0).app _
        (valueAt hT v₁ K))) (((valueFaces hT K hTc F).face₁.map
          (source (associativeMonoidal E.proj) g)).map (pullback.fst E.proj (NDelta.cut 1)))) :=
    (O.isUniversal_toValue pt).comp
      (isUniversalArrow_edgeClass E (isTensorTriple hg hp (valueFaces hT K hTc F)).2.2.2)
  have key := face_ext P (X := X) (X₀ := X) (X₁ := X)
    (b := (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ a)))
    (a := markedColour hψ hg v₀) (a' := markedColour hψ hg v₀)
    (ba := markedColour hψ hg v₁) (ac := valueColour hT hg v₀ K)
    (c := (assocColours E).obj (HomotopyCategory.mk K)) ho (𝟙 X) (𝟙 X)
    (valueIso O hψ hT hg v₁ K).hom
    ((actionIso hg hp (valueFaces hT K hTc F)).hom ≫ eqToHom hab ▷ valueColour hT hg v₀ K)
    (actionIso hg hp (F.map ψ (marked_comp hψ) hψc)).hom (valueIso O hψ hT hg v₀ K).hom
    (𝟙 (markedColour hψ hg v₀))
    (ob := O.toMarked.app pt ≫
      edgeClass E ((entryEdge a).map (pullback.fst E.proj (NDelta.cut 1))))
    (oa := O.toMarked.app pt ≫ opClass E (a := (associativeUnderlying E.proj).app _
      ((fibreSource hg.1 0).app _ ((fibreMap ψ (marked_comp hψ) _).app _ v₀)))
      (((F.face₀.map ψ).map (source (associativeMonoidal E.proj) g)).map
        (pullback.fst E.proj (NDelta.cut 1))))
    (oc := O.toKernel.app pt) (oba := oba) (oac := oac)
    H₁ ?_ Hψ H₀ ?_ ?_ hψ' hv₀ (Category.comp_id _)
  · exact whisker_of_face key
      ((congrArg (_ ◁ ·) (id_whiskerRight _ _)).trans (MonoidalCategory.whiskerLeft_id _ _))
  · have he : (O.toValue.app pt ≫
        edgeClass E ((entryEdge b).map (pullback.fst E.proj (NDelta.cut 1)))) ≫ (eqToHom hab).1 =
        O.toMarked.app pt ≫ edgeClass E ((entryEdge a).map (pullback.fst E.proj (NDelta.cut 1))) :=
      (congrArg (_ ≫ ·) (IsExteriorProduct.eqToHom_colour_val hab)).trans
        (comp_eqToHom_cancel hentry')
    exact (congrArg (fun z => Disjoint (selection
      (x := (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ a))) z) _) he).mp
      ((congrArg (Disjoint · _) (selection_comp_colourHom _ _)).mpr HT)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hv₁
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hT').trans ((combine_tensorMap P _ _ HT (eqToHom hab) (𝟙 _)).trans ?_)))
    exact combine_congr _ ((congrArg (_ ≫ ·) (IsExteriorProduct.eqToHom_colour_val hab)).trans
      (comp_eqToHom_cancel hentry')) (Category.comp_id _) _

end Operations

end transformFamily

end InfinityCat
