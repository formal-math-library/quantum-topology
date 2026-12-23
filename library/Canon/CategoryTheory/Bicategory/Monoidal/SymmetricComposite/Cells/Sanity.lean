/-
Tests for the comparison cells of a composite of symmetric monoidal homomorphisms: their laws,
their boundaries in the chaotic bicategory of a monoid, and their values in the double delooping of
`ℤ/4` and in the skeletal 2-category on `ℤ/2`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Cells
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.ChaoticSymmetricHomData
import Canon.Lemmas.Bicategory.DeloopFourCoboundary
import Canon.Lemmas.Bicategory.DeloopFourUnit
import Canon.Lemmas.Bicategory.TensorComparisonModels
import Canon.Lemmas.FurtherTheory.SkeletalComparison
import Canon.Lemmas.Supplements.Bicategory.CompositeCells

namespace SymBicatComp.CellsSanity

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Laws

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}} (H : SymmetricMonoidalHomomorphism M M')
  (K : SymmetricMonoidalHomomorphism M' M'')

/-- For symmetric monoidal homomorphisms `H` and `K` the pasted cells are the cells of the
composite homomorphism `KH`. -/
theorem eq_comp :
    compIota H.ι K.ι = (H.comp K).ι ∧ compOmega H.χ K.χ H.ω K.ω = (H.comp K).ω ∧
      compGamma H.χ K.χ H.γ K.γ = (H.comp K).γ ∧ compDelta H.χ K.χ H.δ K.δ = (H.comp K).δ ∧
      compBraidCell H.χ K.χ H.u K.u = (H.comp K).u :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The pasted cells are modifications: `ω`, `γ`, `δ` and `u` are natural with respect to the
naturality cells of `χ_{KH}`. -/
theorem cells_natural :
    TensorComparison.AssocCellNatural (compChi H.χ K.χ).hom (compOmega H.χ K.χ H.ω K.ω) ∧
      TensorComparison.LeftUnitCellNatural (compChi H.χ K.χ).hom (compIota H.ι K.ι).hom
        (compGamma H.χ K.χ H.γ K.γ) ∧
      TensorComparison.RightUnitCellNatural (compChi H.χ K.χ).hom (compIota H.ι K.ι).hom
        (compDelta H.χ K.χ H.δ K.δ) ∧
      TensorComparison.BraidingCellNatural (Br := M.sylleptic.toBraidedMonoidalBicategory)
        (Br' := M''.sylleptic.toBraidedMonoidalBicategory) (compChi H.χ K.χ).hom
        (compBraidCell H.χ K.χ H.u K.u) :=
  ⟨(H.comp K).ω_naturality, (H.comp K).γ_naturality, (H.comp K).δ_naturality,
    (H.comp K).u_naturality⟩

/-- The pasted cells satisfy (HTA1) and (HTA2). -/
theorem cells_hta :
    TensorComparison.HTA1 (compChi H.χ K.χ).hom (compOmega H.χ K.χ H.ω K.ω)
        M.monoidal.pentagonator M''.monoidal.pentagonator ∧
      TensorComparison.HTA2 (compChi H.χ K.χ).hom (compIota H.ι K.ι).hom
        (compOmega H.χ K.χ H.ω K.ω) (compGamma H.χ K.χ H.γ K.γ) (compDelta H.χ K.χ H.δ K.δ)
        M.monoidal.twoUnitors M''.monoidal.twoUnitors :=
  ⟨(H.comp K).hta1, (H.comp K).hta2⟩

/-- The pasted cells satisfy (BHA1) and (BHA2). -/
theorem cells_bha (A B C : M.carrier) :
    (TensorComparison.bha1a (Br := M.sylleptic.toBraidedMonoidalBicategory)
        (Br' := M''.sylleptic.toBraidedMonoidalBicategory) (compChi H.χ K.χ).hom
        (compOmega H.χ K.χ H.ω K.ω) (compBraidCell H.χ K.χ H.u K.u) A B C).hom =
      (TensorComparison.bha1b (compChi H.χ K.χ).hom
        (compOmega H.χ K.χ H.ω K.ω) (compBraidCell H.χ K.χ H.u K.u) A B C).hom ∧
    (TensorComparison.bha2a (Br := M.sylleptic.toBraidedMonoidalBicategory)
        (Br' := M''.sylleptic.toBraidedMonoidalBicategory) (compChi H.χ K.χ).hom
        (compOmega H.χ K.χ H.ω K.ω) (compBraidCell H.χ K.χ H.u K.u) A B C).hom =
      (TensorComparison.bha2b (compChi H.χ K.χ).hom
        (compOmega H.χ K.χ H.ω K.ω) (compBraidCell H.χ K.χ H.u K.u) A B C).hom :=
  ⟨(H.comp K).bha1 A B C, (H.comp K).bha2 A B C⟩

/-- The pasted braiding cell satisfies (SHA1). -/
theorem cells_sha : TensorComparison.SyllepsisCompatible (Sy := M.sylleptic)
    (Sy' := M''.sylleptic) (compChi H.χ K.χ).hom (compBraidCell H.χ K.χ H.u K.u) :=
  (H.comp K).sha1

end Laws

section Records

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

/-- Link to the records of cells: their operations `compUnit`, `compAssoc`, `compLeftUnit` and
`compRightUnit` are the pasted cells. -/
theorem eq_records (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'') :
    compIota H.ι K.ι = H.compUnit K ∧ compOmega H.χ K.χ H.ω K.ω = H.compAssoc K ∧
      compGamma H.χ K.χ H.γ K.γ = H.compLeftUnit K ∧
      compDelta H.χ K.χ H.δ K.δ = H.compRightUnit K :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Link to the records of braided cells: their operation `compBraid` is the pasted braiding
cell. -/
theorem eq_braidedRecord {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''}
    {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}
    {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
    {Br'' : BraidedMonoidalBicategory S'' π'' hπ'' U'' ν''}
    (H : BraidedMonoidalHomomorphismData Br Br') (K : BraidedMonoidalHomomorphismData Br' Br'') :
    compBraidCell H.χ K.χ H.u K.u = H.compBraid K :=
  rfl

end Records

section Boundaries

open ChaoticSymmetric

/-- The two 1-cells between which an invertible 2-cell of the chaotic bicategory of a monoid runs,
as elements of the monoid. -/
def ends {M : Type} [Monoid M] {X Y : MonoidalSingleObj (ChaoticMonoid M)} {f g : X ⟶ Y}
    (_ : f ≅ g) : M × M :=
  (elt f, elt g)

/-- In the chaotic bicategory of a monoid, where the 1-cells are the elements and compose by the
product, let `ι_H` be the element `i` and `ι_K` the element `i₂`, with adjoint inverses `1`, and let
`K` be the function `h₂` on 1-cells. Then `ι_{KH}` is `i₂ · h₂(i)`, first `ι_K` and then `K(ι_H)`,
and its adjoint inverse is `h₂(1)`. -/
theorem chaotic_compIota {M : Type} [Monoid M] (h₂ : M → M) (i i₂ : M) :
    elt (compIota (homDataOf id 1 i (fun x _ => x) 1 1 1 (fun x _ => x) 1 1 1).ι
        (homDataOf h₂ 1 i₂ (fun x _ => x) 1 1 1 (fun x _ => x) 1 1 1).ι).hom = i₂ * h₂ i ∧
      elt (compIota (homDataOf id 1 i (fun x _ => x) 1 1 1 (fun x _ => x) 1 1 1).ι
        (homDataOf h₂ 1 i₂ (fun x _ => x) 1 1 1 (fun x _ => x) 1 1 1).ι).inv = h₂ 1 :=
  ⟨rfl, mul_one _⟩

variable {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M) (t t' t'' : M → M → M)
  (a a' a'' l l' l'' r r' r'' b b' b'' : M) (A B C : MonoidalSingleObj (ChaoticMonoid M))

/-- The outer paths of the pasting diagram of `ω_{KH}`, read in the chaotic bicategory of a monoid:
for the component `c₂ · h₂(c)` of `χ_{KH}` they are `χ ⊗ 1, χ, KH(a)` and `a″, 1 ⊗ χ, χ`. -/
theorem chaotic_compOmega :
    ends (compOmega (homDataOf h c i t a l r t' a' l' r').χ
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').χ
        (homDataOf h c i t a l r t' a' l' r').ω
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').ω A B C) =
      (t'' (c₂ * h₂ c) 1 * (c₂ * h₂ c * h₂ (h a)), a'' * (t'' 1 (c₂ * h₂ c) * (c₂ * h₂ c))) :=
  rfl

/-- The outer paths of the pasting diagram of `γ_{KH}`: `l″` and `ι ⊗ 1, χ, KH(l)`. -/
theorem chaotic_compGamma :
    ends (compGamma (homDataOf h c i t a l r t' a' l' r').χ
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').χ
        (homDataOf h c i t a l r t' a' l' r').γ
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').γ A) =
      (l'', t'' (i₂ * h₂ i) 1 * (c₂ * h₂ c * h₂ (h l))) :=
  rfl

/-- The outer paths of the pasting diagram of `δ_{KH}`: `1 ⊗ ι, χ, KH(r)` and `r″`, for right
unitors `a ⊗ 1 → a` of component `1`. -/
theorem chaotic_compDelta :
    ends (compDelta (homDataOf h c i t a l r t' a' l' r').χ
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').χ
        (homDataOf h c i t a l r t' a' l' r').δ
        (homDataOf h₂ c₂ i₂ t' a' l' r' t'' a'' l'' r'').δ A) =
      (t'' 1 (i₂ * h₂ i) * (c₂ * h₂ c * h₂ (h 1)), 1) :=
  rfl

/-- The outer paths of the pasting diagram of `u_{KH}`: `β″, χ` and `χ, KH(β)`. -/
theorem chaotic_compBraidCell :
    ends (compBraidCell (symDataOf h c i t a b t' a' b').χ
        (symDataOf h₂ c₂ i₂ t' a' b' t'' a'' b'').χ
        (symDataOf h c i t a b t' a' b').u (symDataOf h₂ c₂ i₂ t' a' b' t'' a'' b'').u A B) =
      (b'' * (c₂ * h₂ c), c₂ * h₂ c * h₂ (h b)) :=
  rfl

end Boundaries

section Deloop

open DeloopFour

/-- In the double delooping of `ℤ/4` let `K` multiply 2-cells by `k₂` and have unit constraint
`i₂`. For `ι_H` and `ι_K` with units `q` and `q₂` the unit of `ι_{KH}` is `q₂ + k₂ q - 2 i₂`, and
its counit is the negative. -/
theorem deloop_compIota (k₂ i₂ q q₂ : ZMod 4) :
    val (compIota (K := scaleTw k₂ i₂) (unitShift q) (unitShift q₂)).unit.hom =
        q₂ + k₂ * q - 2 * i₂ ∧
      val (compIota (K := scaleTw k₂ i₂) (unitShift q) (unitShift q₂)).counit.hom =
        -(q₂ + k₂ * q - 2 * i₂) := by
  revert k₂ i₂ q q₂
  decide +kernel

/-- In the double delooping of `ℤ/4` let `H` and `K` multiply 2-cells by `k` and `k₂`, with
associativity cells `w` and `w₂`. The associativity cell of the composite is `k₂ w + w₂`. -/
theorem deloop_compOmega (k w k₂ w₂ : ZMod 4) :
    val (compOmega (scaleComparison k) (scaleComparison k₂) (fun _ _ _ => isoOf w)
      (fun _ _ _ => isoOf w₂) pt pt pt).hom = k₂ * w + w₂ := by
  revert k w k₂ w₂
  decide +kernel

/-- The left unit cell of a composite in the double delooping of `ℤ/4`. The unit constraint of `K`
and the naturality cell of `χ_K` have value `i₂`, and both enter: for left unit cells `g` and `g₂`
that of the composite is `k₂ g + g₂ + 2 i₂`. -/
theorem deloop_compGamma (k g k₂ i₂ g₂ : ZMod 4) :
    val (compGamma (U := tensorUnit) (U' := tensorUnit) (U'' := tensorUnit)
      (ιH := Bicategory.Equivalence.id pt) (ιK := Bicategory.Equivalence.id pt)
      (scaleComparison k) (chiTw k₂ i₂ 0) (fun _ => isoOf g) (fun _ => isoOf g₂) pt).hom =
        k₂ * g + g₂ + 2 * i₂ := by
  revert k g k₂ i₂ g₂
  decide +kernel

/-- The right unit cell of a composite in the double delooping of `ℤ/4`: for right unit cells `d`
and `d₂` it is `k₂ d + d₂ + 2 i₂`. -/
theorem deloop_compDelta (k d k₂ i₂ d₂ : ZMod 4) :
    val (compDelta (U := tensorUnit) (U' := tensorUnit) (U'' := tensorUnit)
      (ιH := Bicategory.Equivalence.id pt) (ιK := Bicategory.Equivalence.id pt)
      (scaleComparison k) (chiTw k₂ i₂ 0) (fun _ => isoOf d) (fun _ => isoOf d₂) pt).hom =
        k₂ * d + d₂ + 2 * i₂ := by
  revert k d k₂ i₂ d₂
  decide +kernel

/-- The braiding cell of a composite in the double delooping of `ℤ/4`, for braiding cells `v` and
`v₂`, is `k₂ v + v₂`. -/
theorem deloop_compBraidCell (k v k₂ v₂ : ZMod 4) :
    val (compBraidCell (β := (symmetricOver 0 0 0).braiding) (β' := (symmetricOver 0 0 0).braiding)
      (β'' := (symmetricOver 0 0 0).braiding) (scaleComparison k) (scaleComparison k₂)
      (fun _ _ => isoOf v) (fun _ _ => isoOf v₂) pt pt).hom = k₂ * v + v₂ := by
  revert k v k₂ v₂
  decide +kernel

end Deloop

section Objects

open DeloopFour

variable (f : Disc →+o Disc) (k₂ : ZMod 4) (a b c : Disc)

/-- The objects at which the cells of the factors enter `ω_{KH}`, for homomorphisms from the
discrete bicategory of `ℤ/4`: after the homomorphism of `f` the cell `ω_K` is read at the images of
the three objects, and before multiplication by `k₂` the cell `ω_H` is read at the objects. -/
theorem discrete_compOmega (w : Disc → Disc → Disc → ZMod 4) (w₂ : ZMod 4) :
    val (compOmega (ThinModel.homData f).χ pairingHomData.χ (ThinModel.homData f).ω
        (fun A B C => isoOf (w A.as B.as C.as)) ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = w (f a) (f b) (f c) ∧
      val (compOmega pairingHomData.χ (scaleComparison k₂)
        (fun A B C => isoOf (w A.as B.as C.as)) (fun _ _ _ => isoOf w₂) ⟨a⟩ ⟨b⟩ ⟨c⟩).hom =
          k₂ * w a b c + w₂ := by
  have core : ∀ x : ZMod 4, val (compOmega (ThinModel.homData (OrderAddMonoidHom.id Disc)).χ
      pairingHomData.χ (ThinModel.homData (OrderAddMonoidHom.id Disc)).ω
      (fun _ _ _ => isoOf x) ⟨0⟩ ⟨0⟩ ⟨0⟩).hom = x := by
    decide +kernel
  have core' : ∀ k₂ x w₂ : ZMod 4, val (compOmega pairingHomData.χ (scaleComparison k₂)
      (fun _ _ _ => isoOf x) (fun _ _ _ => isoOf w₂) ⟨0⟩ ⟨0⟩ ⟨0⟩).hom = k₂ * x + w₂ := by
    decide +kernel
  exact ⟨core _, core' _ _ _⟩

/-- The objects at which the cells of the factors enter `γ_{KH}`: `γ_K` at `H A` and `γ_H` at
`A`. -/
theorem discrete_compGamma (g : Disc → ZMod 4) (g₂ : ZMod 4) :
    val (compGamma (U := ThinModel.tensorUnit Disc) (U' := ThinModel.tensorUnit Disc)
        (U'' := tensorUnit) (ιK := pairingHomData.ι) (ThinModel.homData f).χ pairingHomData.χ
        (ThinModel.homData f).γ (fun A => isoOf (g A.as)) ⟨a⟩).hom = g (f a) ∧
      val (compGamma (U := ThinModel.tensorUnit Disc) (U' := tensorUnit) (U'' := tensorUnit)
        (ιH := pairingHomData.ι) (ιK := Bicategory.Equivalence.id pt) pairingHomData.χ
        (scaleComparison k₂) (fun A => isoOf (g A.as)) (fun _ => isoOf g₂) ⟨a⟩).hom =
          k₂ * g a + g₂ := by
  have core : ∀ x : ZMod 4, val (compGamma (U := ThinModel.tensorUnit Disc)
      (U' := ThinModel.tensorUnit Disc) (U'' := tensorUnit) (ιK := pairingHomData.ι)
      (ThinModel.homData (OrderAddMonoidHom.id Disc)).χ pairingHomData.χ
      (ThinModel.homData (OrderAddMonoidHom.id Disc)).γ (fun _ => isoOf x) ⟨0⟩).hom = x := by
    decide +kernel
  have core' : ∀ k₂ x g₂ : ZMod 4, val (compGamma (U := ThinModel.tensorUnit Disc)
      (U' := tensorUnit) (U'' := tensorUnit) (ιH := pairingHomData.ι)
      (ιK := Bicategory.Equivalence.id pt) pairingHomData.χ (scaleComparison k₂)
      (fun _ => isoOf x) (fun _ => isoOf g₂) ⟨0⟩).hom = k₂ * x + g₂ := by
    decide +kernel
  exact ⟨core _, core' _ _ _⟩

/-- The objects at which the cells of the factors enter `δ_{KH}`: `δ_K` at `H A` and `δ_H` at
`A`. -/
theorem discrete_compDelta (d : Disc → ZMod 4) (d₂ : ZMod 4) :
    val (compDelta (U := ThinModel.tensorUnit Disc) (U' := ThinModel.tensorUnit Disc)
        (U'' := tensorUnit) (ιK := pairingHomData.ι) (ThinModel.homData f).χ pairingHomData.χ
        (ThinModel.homData f).δ (fun A => isoOf (d A.as)) ⟨a⟩).hom = d (f a) ∧
      val (compDelta (U := ThinModel.tensorUnit Disc) (U' := tensorUnit) (U'' := tensorUnit)
        (ιH := pairingHomData.ι) (ιK := Bicategory.Equivalence.id pt) pairingHomData.χ
        (scaleComparison k₂) (fun A => isoOf (d A.as)) (fun _ => isoOf d₂) ⟨a⟩).hom =
          k₂ * d a + d₂ := by
  have core : ∀ x : ZMod 4, val (compDelta (U := ThinModel.tensorUnit Disc)
      (U' := ThinModel.tensorUnit Disc) (U'' := tensorUnit) (ιK := pairingHomData.ι)
      (ThinModel.homData (OrderAddMonoidHom.id Disc)).χ pairingHomData.χ
      (ThinModel.homData (OrderAddMonoidHom.id Disc)).δ (fun _ => isoOf x) ⟨0⟩).hom = x := by
    decide +kernel
  have core' : ∀ k₂ x d₂ : ZMod 4, val (compDelta (U := ThinModel.tensorUnit Disc)
      (U' := tensorUnit) (U'' := tensorUnit) (ιH := pairingHomData.ι)
      (ιK := Bicategory.Equivalence.id pt) pairingHomData.χ (scaleComparison k₂)
      (fun _ => isoOf x) (fun _ => isoOf d₂) ⟨0⟩).hom = k₂ * x + d₂ := by
    decide +kernel
  exact ⟨core _, core' _ _ _⟩

/-- The objects at which the cells of the factors enter `u_{KH}`: `u_K` at `H A`, `H B` and `u_H` at
`A`, `B`. -/
theorem discrete_compBraidCell (v : Disc → Disc → ZMod 4) (v₂ : ZMod 4) :
    val (compBraidCell (β'' := (symmetricOver 0 0 0).braiding) (ThinModel.homData f).χ
        pairingHomData.χ (ThinModel.syllepticData f).u
        (fun A B => isoOf (v A.as B.as)) ⟨a⟩ ⟨b⟩).hom = v (f a) (f b) ∧
      val (compBraidCell (β := ThinModel.braiding Disc) (β' := (symmetricOver 0 0 0).braiding)
        (β'' := (symmetricOver 0 0 0).braiding) pairingHomData.χ (scaleComparison k₂)
        (fun A B => isoOf (v A.as B.as)) (fun _ _ => isoOf v₂) ⟨a⟩ ⟨b⟩).hom =
          k₂ * v a b + v₂ := by
  have core : ∀ x : ZMod 4, val (compBraidCell (β'' := (symmetricOver 0 0 0).braiding)
      (ThinModel.homData (OrderAddMonoidHom.id Disc)).χ pairingHomData.χ
      (ThinModel.syllepticData (OrderAddMonoidHom.id Disc)).u
      (fun _ _ => isoOf x) ⟨0⟩ ⟨0⟩).hom = x := by
    decide +kernel
  have core' : ∀ k₂ x v₂ : ZMod 4, val (compBraidCell (β := ThinModel.braiding Disc)
      (β' := (symmetricOver 0 0 0).braiding) (β'' := (symmetricOver 0 0 0).braiding)
      pairingHomData.χ (scaleComparison k₂) (fun _ _ => isoOf x) (fun _ _ => isoOf v₂)
      ⟨0⟩ ⟨0⟩).hom = k₂ * x + v₂ := by
    decide +kernel
  exact ⟨core _, core' _ _ _⟩

end Objects

section Skeletal

open SkeletalZTwo FurtherTheory.SkeletalComparison

/-- The pairs of 1-cells at which the naturality cells of `χ_K` enter `ω_{KH}`. In the skeletal
2-category on `ℤ/2` the component of `χ_H` is the non-identity 1-cell, and `χ_K` has the naturality
cell `f₁ f₂ + s f₁ + t f₂` at `(f₁, f₂)`: the cell at `(χ_H, 1)` contributes `s` and that at
`(1, χ_H)` contributes `t`. -/
theorem skeletal_compOmega (s t w w₂ : ZMod 2) :
    (compOmega chiOne (chiProductTwist s t)
      (fun _ _ _ => isoLbl w (by decide : (1 : ZMod 2) + 0 + (1 + 0) = 0 + (0 + 1 + 1)))
      (fun _ _ _ => isoLbl w₂ (by decide : (0 : ZMod 2) + 0 + (0 + 0) = 0 + (0 + 0 + 0)))
      Pt.pt Pt.pt Pt.pt).hom.lbl = w + w₂ + s + t := by
  revert s t w w₂
  decide +kernel

/-- The naturality cell of `χ_K` at `(ι_H, 1)` enters `γ_{KH}` with the value `s`, and the
composition cell of `K` at `ι_H ⊗ 1`, `χ_H` with the value `1`. -/
theorem skeletal_compGamma (s t g g₂ : ZMod 2) :
    (compGamma (U := tensorUnit) (U' := tensorUnit) (U'' := tensorUnit) (ιH := iotaOne)
      (ιK := Bicategory.Equivalence.id Pt.pt) chiOne (chiProductTwist s t)
      (fun _ => isoLbl g (by decide : (0 : ZMod 2) = 1 + 0 + (1 + 0)))
      (fun _ => isoLbl g₂ (by decide : (0 : ZMod 2) = 0 + 0 + (0 + 0))) Pt.pt).hom.lbl =
        g + g₂ + s + 1 := by
  revert s t g g₂
  decide +kernel

/-- The naturality cell of `χ_K` at `(1, ι_H)` enters `δ_{KH}` with the value `t`, and the
composition cell of `K` at `1 ⊗ ι_H`, `χ_H` with the value `1`. -/
theorem skeletal_compDelta (s t d d₂ : ZMod 2) :
    (compDelta (U := tensorUnit) (U' := tensorUnit) (U'' := tensorUnit) (ιH := iotaOne)
      (ιK := Bicategory.Equivalence.id Pt.pt) chiOne (chiProductTwist s t)
      (fun _ => isoLbl d (by decide : (0 : ZMod 2) + 1 + (1 + 0) = 0))
      (fun _ => isoLbl d₂ (by decide : (0 : ZMod 2) + 0 + (0 + 0) = 0)) Pt.pt).hom.lbl =
        d + d₂ + t + 1 := by
  revert s t d d₂
  decide +kernel

end Skeletal

end SymBicatComp.CellsSanity

namespace Supplements.CompositeCells

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory SymBicatComp
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- A pasting of the shape of `γ_{KH}` in an arbitrary bicategory, read backwards. -/
theorem pasting_inv {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d d' e f : B} {p : a ⟶ c}
    {q : a ⟶ b} {r r' : b ⟶ c} {x : c ⟶ d} {k₂ : d ⟶ e} {k₃ : e ⟶ f} {x' : b ⟶ d'} {m : d' ⟶ d}
    {l : d' ⟶ f} {l' : a ⟶ f} (γ : l' ≅ q ≫ x' ≫ l) (g : l ≅ m ≫ k₂ ≫ k₃)
    (n : r' ≫ x ≅ x' ≫ m) (t : r ≅ r') (s : p ≅ q ≫ r) :
    (γ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ g) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso n.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso _ t.symm ≪≫ s.symm) _ ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm).inv =
      s.hom ▷ ((x ≫ k₂) ≫ k₃) ⊗≫ q ◁ (t.hom ▷ x ≫ n.hom) ▷ (k₂ ≫ k₃) ⊗≫ q ◁ x' ◁ g.inv ⊗≫
        γ.inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

/-- The left unit cell of `KH` in the direction in which the source draws it, from
`ι ⊗ 1, χ, KH(l)` to `l″`. It is the pasting of the source's figure: the product `ι_{KH} ⊗ 1` is
split, the naturality cell of `χ_K` moves `K(ι_H) ⊗ 1` past `χ_K`, then come the image under `K` of
the printed left unit cell of `H` at `A` and the printed left unit cell of `K` at `H A`. The
associativity and the braiding cell of `KH` have this form too (`compOmega_inv`,
`compBraidCell_inv`). -/
theorem compGamma_inv (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')
    (A : M) :
    (compGamma H.χ K.χ H.γ K.γ A).inv =
      (compTensorId S'' K.ι.hom (K.map H.ι.hom) (K.obj (H.obj A))).hom ▷
          ((K.χApp (H.obj U.unit) (H.obj A) ≫ K.map (H.χApp U.unit A)) ≫
            K.map (H.map (U.lApp A))) ⊗≫
        S''.tensorHom K.ι.hom (𝟙 _) ◁ (natTensorId K.χ.hom H.ι.hom (H.obj A)).hom ▷
          (K.map (H.χApp U.unit A) ≫ K.map (H.map (U.lApp A))) ⊗≫
        S''.tensorHom K.ι.hom (𝟙 _) ◁ K.χApp U'.unit (H.obj A) ◁
          ((K.mapComp₃ _ _ _).inv ≫ K.map₂ (H.γFig A).hom) ⊗≫ (K.γFig (H.obj A)).hom :=
  pasting_inv (K.γ (H.obj A)) (K.map₂Iso (H.γ A) ≪≫ K.mapComp₃ _ _ _)
    (K.χNat H.ι.hom (𝟙 (H.obj A))) (S''.tensorHomIso (Iso.refl _) (K.mapId _).symm)
    (compTensorId S'' K.ι.hom (K.map H.ι.hom) (K.obj (H.obj A)))

end Supplements.CompositeCells
