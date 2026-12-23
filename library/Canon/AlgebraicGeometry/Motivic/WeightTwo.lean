import Canon.RingTheory.KTheory.Bloch
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.DFinsupp.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sober

universe u

open AddCommGroup Additive TensorProduct Order

namespace TopologicalSpace.IrreducibleCloseds

/-- `X(k)`: the irreducible closed subsets (subvarieties) `Y ⊆ X` of codimension `k`, i.e. the
longest chain `Y = Y₀ ⊊ Y₁ ⊊ ⋯ ⊊ Y_k` of irreducible closed subsets has length `k`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-not-set-of-codimension-k-subvarieties-x-k. -/
def codim (X : Type*) [TopologicalSpace X] (k : ℕ) : Set (IrreducibleCloseds X) :=
  {Y | coheight Y = k}

end TopologicalSpace.IrreducibleCloseds

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]
  (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))

/-- `Q(Y)` for `Y ∈ X(1)` with generic point `y`: the residue field of the valuation `v_Y`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: 15.2, (15.1) (author and title not given here).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
abbrev codimOneResidueField (y : {z : X // coheight z = 1}) : Type u :=
  IsLocalRing.ResidueField (@codimOneValuation X _ y.1 (hX y.1 y.2)).valuationSubring

/-- For `y ⤳ w`, the map `O_{X,w} → O_{X,y} → Q(Y)`; its image is the local ring `O_{Y,w}` of
`Y = \overline{{y}}` at `w` and its kernel the prime of `Y` in `O_{X,w}`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: 15.2, (15.1) (author and title not given here).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
noncomputable def residueOfSpecializes {y : {z : X // coheight z = 1}} {w : X} (h : y.1 ⤳ w) :
    X.presheaf.stalk w →+* X.codimOneResidueField hX y :=
  letI := hX y.1 y.2
  (IsLocalRing.residue _).comp <| ((algebraMap (X.presheaf.stalk y.1) X.functionField).comp
    (X.presheaf.stalkSpecializes h).hom).codRestrict
      (@codimOneValuation X _ y.1 (hX y.1 y.2)).valuationSubring
      fun _ => (Valuation.mem_valuationSubring_iff _ _).2
        (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _)

/-- `⊕_{Y ∈ X(1)} Q(Y)*`, the degree-3 term of `Γ(X;2)`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: 15.2, (15.1) (author and title not given here).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
abbrev residueSum : Type u :=
  Π₀ y : {z : X // coheight z = 1}, Additive (X.codimOneResidueField hX y)ˣ

/-- The kernel of `O_{X,w} → Q(Y)` is a prime (the prime of `Y` in `O_{X,w}`), so
`O_{Y,w} = O_{X,w}/𝔭_Y` is a domain.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: 15.2, (15.1) (author and title not given here).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
instance isPrime_ker_residueOfSpecializes {y : {z : X // coheight z = 1}} {w : X} (h : y.1 ⤳ w) :
    (RingHom.ker (X.residueOfSpecializes hX h)).IsPrime :=
  RingHom.ker_isPrime _

section Complex

variable [IsNoetherian X]

open Classical in
/-- The weight-two motivic complex `Γ(X;2)`:
`B₂(Q(X)) --δ--> Λ²Q(X)* --Res--> ⊕_{Y ∈ X(1)} Q(Y)* --div--> ⊕_{W ∈ X(2)} ℤ`
(`B₂` in degree 1).
`X` is Noetherian. `δ` is `BlochGroup.delta`; `Res` is the tame symbol at each `Y`; the
`W`-coefficient of `div f`, `f ∈ Q(Y)*`, is Fulton's order `ord_W a - ord_W b` for `f = a/b`,
`a, b ∈ O_{Y,W} = O_{X,W}/𝔭_Y`, `ord_W` Mathlib's `Ring.ord` on `O_{Y,W}` (this is `ord` on the
normalisation of `Y`, pushed down), and `0` if `W ⊄ Y`. Both maps are data pinned by these
formulas.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: §15.2, (15.1) (author and title not recoverable).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
structure WeightTwoMotivicComplex [IsNoetherian X] where
  /-- `Res : Λ²Q(X)* → ⊕_{Y ∈ X(1)} Q(Y)*`. -/
  res : ExteriorSquare (Additive X.functionFieldˣ) →+ X.residueSum hX
  /-- Its `Y`-component is the tame symbol at `Y`. -/
  res_apply : ∀ t y, res t y = X.tameSymbol hX t y
  /-- `div : ⊕_{Y ∈ X(1)} Q(Y)* → ⊕_{W ∈ X(2)} ℤ`. -/
  div : X.residueSum hX →+ ({w : X // coheight w = 2} →₀ ℤ)
  /-- For `W ⊆ Y` and `f = ā/b̄` with `a, b ∈ O_{X,W}`, `ord_W f = ord_W ā - ord_W b̄`, `ord_W` the
  order `Ring.ordMonoidWithZeroHom` (`= exp ∘ Ring.ord`) of `O_{Y,W} = O_{X,W}/𝔭_Y`. -/
  div_single : ∀ (y : {z : X // coheight z = 1}) (w : {w : X // coheight w = 2}) (h : y.1 ⤳ w.1)
    (f : (X.codimOneResidueField hX y)ˣ) (a b : X.presheaf.stalk w.1),
    X.residueOfSpecializes hX h b ≠ 0 →
      (f : X.codimOneResidueField hX y) * X.residueOfSpecializes hX h b =
        X.residueOfSpecializes hX h a →
    Ring.ordMonoidWithZeroHom (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
        (Ideal.Quotient.mk _ a) =
      WithZero.exp (div (DFinsupp.single y (ofMul f)) w) *
        Ring.ordMonoidWithZeroHom
          (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
          (Ideal.Quotient.mk _ b)
  /-- `ord_W f = 0` when `W ⊄ Y`. -/
  div_single_of_not : ∀ (y : {z : X // coheight z = 1}) (w : {w : X // coheight w = 2}),
    ¬ y.1 ⤳ w.1 → ∀ f, div (DFinsupp.single y (ofMul f)) w = 0

namespace WeightTwoMotivicComplex

variable {X hX} (C : X.WeightTwoMotivicComplex hX)

/-- `δ ⊗ ℚ : B₂(Q(X)) ⊗ ℚ → Λ²Q(X)* ⊗ ℚ`, the first differential of `Γ(X;2) ⊗ ℚ`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: §15.2, (15.1) (author and title not recoverable).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
noncomputable def d₁ : ℚ ⊗[ℤ] BlochGroup X.functionField →ₗ[ℚ]
    ℚ ⊗[ℤ] ExteriorSquare (Additive X.functionFieldˣ) :=
  LinearMap.liftBaseChange ℚ
    ((TensorProduct.comm ℤ _ ℚ).toLinearMap ∘ₗ
      (BlochGroup.delta (F := X.functionField)).toIntLinearMap)

/-- `Res ⊗ ℚ`, the second differential of `Γ(X;2) ⊗ ℚ`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: §15.2, (15.1) (author and title not recoverable).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
noncomputable def d₂ : ℚ ⊗[ℤ] ExteriorSquare (Additive X.functionFieldˣ) →ₗ[ℚ]
    ℚ ⊗[ℤ] X.residueSum hX :=
  (AddMonoidHom.toIntLinearMap (M := ExteriorSquare (Additive X.functionFieldˣ))
    (M₂ := X.residueSum hX)
    C.res).baseChange ℚ

/-- `div ⊗ ℚ`, the third differential of `Γ(X;2) ⊗ ℚ`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: §15.2, (15.1) (author and title not recoverable).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
noncomputable def d₃ : ℚ ⊗[ℤ] X.residueSum hX →ₗ[ℚ] ℚ ⊗[ℤ] ({w : X // coheight w = 2} →₀ ℤ) :=
  (AddMonoidHom.toIntLinearMap
    (M := X.residueSum hX)
    (M₂ := {w : X // coheight w = 2} →₀ ℤ) C.div).baseChange ℚ

/-- `H^i(X, ℚ_M(2)) = H^i(Γ(X;2)) ⊗ ℚ = ker dᵢ / im dᵢ₋₁`, `Γ(X;2)` in degrees `1, …, 4`
(`0` in every other degree), as a `ℚ`-vector space.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, eq. (96).
See more: §15.2, (15.1) (author and title not recoverable).
Catalogue: qt-def-weight-two-motivic-complex-x-2. -/
noncomputable def cohomology : ℕ → ModuleCat.{u} ℚ
  | 1 => .of ℚ (LinearMap.ker (d₁ (X := X)))
  | 2 => .of ℚ (LinearMap.ker C.d₂ ⧸
      (LinearMap.range (d₁ (X := X))).comap (LinearMap.ker C.d₂).subtype)
  | 3 => .of ℚ (LinearMap.ker C.d₃ ⧸ (LinearMap.range C.d₂).comap (LinearMap.ker C.d₃).subtype)
  | 4 => .of ℚ ((ℚ ⊗[ℤ] ({w : X // coheight w = 2} →₀ ℤ)) ⧸ LinearMap.range C.d₃)
  | _ => .of ℚ PUnit

variable (X hX) in
/-- `⊕_{Y ∈ X(1), Y ∩ V ≠ ∅} Q(Y)*`, the sections over an open `V` of `⊕_Y i_{Y*} Q(Y)*` (`Y` meets
`V` iff its generic point lies in `V`).
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
abbrev residueSumOn (V : X.Opens) : Type u :=
  Π₀ y : {y : {z : X // coheight z = 1} // y.1 ∈ V}, Additive (X.codimOneResidueField hX y.1)ˣ

variable (X) in
/-- `⊕_{W ∈ X(2), W ∈ V} ℤ`, the sections over an open `V` of `⊕_W i_{W*} ℤ`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
abbrev divisorSumOn (V : X.Opens) : Type u :=
  {w : {w : X // coheight w = 2} // w.1 ∈ V} →₀ ℤ

variable (X hX) in
/-- Restriction `⊕_{Y ∈ X(1)} Q(Y)* → ⊕_{Y ∩ V ≠ ∅} Q(Y)*` to an open `V`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def residueSumRestrict (V : X.Opens) : X.residueSum hX →+ residueSumOn X hX V :=
  AddMonoidHom.mk'
    (DFinsupp.comapDomain (fun y : {y : {z : X // coheight z = 1} // y.1 ∈ V} => y.1)
      Subtype.val_injective)
    (DFinsupp.comapDomain_add _ _)

variable (X hX) in
/-- Restriction of the sections of `⊕_Y i_{Y*} Q(Y)*` from `V` to an open `U ⊆ V`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def residueSumOnRestrict {U V : X.Opens} (hUV : U ≤ V) :
    residueSumOn X hX V →+ residueSumOn X hX U :=
  AddMonoidHom.mk'
    (DFinsupp.comapDomain (fun y : {y : {z : X // coheight z = 1} // y.1 ∈ U} =>
        (⟨y.1, SetLike.le_def.1 hUV y.2⟩ : {y : {z : X // coheight z = 1} // y.1 ∈ V}))
      fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    (DFinsupp.comapDomain_add _ _)

variable (X) in
/-- Restriction `⊕_{W ∈ X(2)} ℤ → ⊕_{W ∈ V} ℤ` to an open `V`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def divisorSumRestrict (V : X.Opens) :
    ({w : X // coheight w = 2} →₀ ℤ) →ₗ[ℤ] divisorSumOn X V :=
  Finsupp.lcomapDomain (fun w : {w : {w : X // coheight w = 2} // w.1 ∈ V} => w.1)
    Subtype.val_injective

variable (X) in
/-- Restriction of the sections of `⊕_W i_{W*} ℤ` from `V` to an open `U ⊆ V`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def divisorSumOnRestrict {U V : X.Opens} (hUV : U ≤ V) :
    divisorSumOn X V →ₗ[ℤ] divisorSumOn X U :=
  Finsupp.lcomapDomain (fun w : {w : {w : X // coheight w = 2} // w.1 ∈ U} =>
      (⟨w.1, SetLike.le_def.1 hUV w.2⟩ : {w : {w : X // coheight w = 2} // w.1 ∈ V}))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

variable (X) in
open Classical in
/-- The degree-1 sheaf of `Γ(2) ⊗ ℚ`: `i_{η*}(B₂(Q(X)) ⊗ ℚ)`, `η` the generic point, the
skyscraper sheaf with value `B₂(Q(X)) ⊗ ℚ` on every open containing `η` (every nonempty open of
the irreducible `X`) and `0` on `∅`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable abbrev blochPresheaf : TopCat.Presheaf (ModuleCat.{u} ℚ) X :=
  skyscraperPresheaf (genericPoint X) (.of ℚ (ℚ ⊗[ℤ] BlochGroup X.functionField))

variable (X) in
open Classical in
/-- The degree-2 sheaf of `Γ(2) ⊗ ℚ`: `i_{η*}(Λ²Q(X)* ⊗ ℚ)`, `η` the generic point, the
skyscraper sheaf with value `Λ²Q(X)* ⊗ ℚ` on every open containing `η` (every nonempty open of
the irreducible `X`) and `0` on `∅`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable abbrev wedgePresheaf : TopCat.Presheaf (ModuleCat.{u} ℚ) X :=
  skyscraperPresheaf (genericPoint X) (.of ℚ (ℚ ⊗[ℤ] ExteriorSquare (Additive X.functionFieldˣ)))

variable (X hX) in
/-- The degree-3 sheaf of `Γ(2) ⊗ ℚ`: `V ↦ (⊕_{Y ∩ V ≠ ∅} Q(Y)*) ⊗ ℚ`, restriction forgetting the
`Y` that miss the smaller open.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def residuePresheaf : TopCat.Presheaf (ModuleCat.{u} ℚ) X where
  obj V := .of ℚ (ℚ ⊗[ℤ] residueSumOn X hX V.unop)
  map i := ModuleCat.ofHom ((AddMonoidHom.toIntLinearMap (M := residueSumOn X hX _)
    (M₂ := residueSumOn X hX _) (residueSumOnRestrict X hX i.unop.le)).baseChange ℚ)
  map_id V := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id, ← LinearMap.baseChange_id]
    exact congrArg _ (LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ← LinearMap.baseChange_comp]
    exact congrArg _ (LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl)

variable (X) in
/-- The degree-4 sheaf of `Γ(2) ⊗ ℚ`: `V ↦ (⊕_{W ∈ V} ℤ) ⊗ ℚ`, restriction forgetting the `W`
outside the smaller open.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def divisorPresheaf : TopCat.Presheaf (ModuleCat.{u} ℚ) X where
  obj V := .of ℚ (ℚ ⊗[ℤ] divisorSumOn X V.unop)
  map i := ModuleCat.ofHom ((divisorSumOnRestrict X i.unop.le).baseChange ℚ)
  map_id V := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id, ← LinearMap.baseChange_id]
    exact congrArg _ (LinearMap.ext fun _ => Finsupp.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ← LinearMap.baseChange_comp]
    exact congrArg _ (LinearMap.ext fun _ => Finsupp.ext fun _ => rfl)

open Classical in
/-- The first differential of `Γ(2) ⊗ ℚ`: `i_{η*}(δ ⊗ ℚ)` between the skyscrapers at the generic
point.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def presheafD₁ : blochPresheaf X ⟶ wedgePresheaf X :=
  (skyscraperPresheafFunctor (genericPoint X)).map (ModuleCat.ofHom (d₁ (X := X)))

open Classical CategoryTheory in
/-- The second differential of `Γ(2) ⊗ ℚ`: over `V ∋ η`, `Res ⊗ ℚ` followed by the projection
onto the `Y` meeting `V`; over `V ∌ η` (i.e. `V = ∅`) the zero map from the terminal value.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def presheafD₂ : wedgePresheaf X ⟶ residuePresheaf X hX where
  app V := if h : genericPoint X ∈ V.unop then
      eqToHom ((skyscraperPresheaf_obj _ _ _).trans (if_pos h)) ≫ ModuleCat.ofHom
      ((AddMonoidHom.toIntLinearMap (M := ExteriorSquare (Additive X.functionFieldˣ))
        (M₂ := residueSumOn X hX V.unop)
        ((residueSumRestrict X hX V.unop).comp C.res)).baseChange ℚ)
    else 0
  naturality U V i := by
    by_cases hV : genericPoint X ∈ V.unop
    · have hU : genericPoint X ∈ U.unop := i.unop.le hV
      have hmap : (wedgePresheaf X).map i = eqToHom ((skyscraperPresheaf_obj _ _ _).trans
          ((if_pos hU).trans ((if_pos hV).symm.trans (skyscraperPresheaf_obj _ _ _).symm))) :=
        dif_pos hV
      have e : ∀ {Z} (g : ModuleCat.of ℚ (ℚ ⊗[ℤ] ExteriorSquare (Additive X.functionFieldˣ)) ⟶ Z),
          (wedgePresheaf X).map i ≫ eqToHom ((skyscraperPresheaf_obj _ _ _).trans (if_pos hV)) ≫
            g = eqToHom ((skyscraperPresheaf_obj _ _ _).trans (if_pos hU)) ≫ g := fun g => by
        rw [hmap, eqToHom_trans_assoc]
      rw [dif_pos hV, dif_pos hU]
      refine (e _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      congr 1
      refine ModuleCat.hom_ext ?_
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, residuePresheaf]
      rw [← LinearMap.baseChange_comp]
      exact congrArg _ (LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl)
    · have : IsEmpty {y : {z : X // coheight z = 1} // y.1 ∈ V.unop} :=
        ⟨fun y => hV ((genericPoint_specializes y.1.1).mem_open V.unop.isOpen y.2)⟩
      have h0 : ∀ x : ℚ ⊗[ℤ] residueSumOn X hX V.unop, x = 0 := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => rfl
        | tmul q m => rw [show m = 0 from DFinsupp.ext isEmptyElim, TensorProduct.tmul_zero]
        | add s t hs ht => rw [hs, ht, add_zero]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => (h0 _).trans (h0 _).symm)

open Classical in
/-- The third differential of `Γ(2) ⊗ ℚ`: over `V`, `div ⊗ ℚ` on the `Y` meeting `V`, followed by
the projection onto the `W ∈ V`.
See more: Fock–Goncharov, Cluster ensembles, §6.4, unnumbered, prose.
Catalogue: qt-con-the-complex-of-sheaves-2. -/
noncomputable def presheafD₃ : residuePresheaf X hX ⟶ divisorPresheaf X where
  app V := ModuleCat.ofHom <| LinearMap.baseChange ℚ <| AddMonoidHom.toIntLinearMap
      (M := residueSumOn X hX V.unop) (M₂ := divisorSumOn X V.unop)
      (DFinsupp.sumAddHom fun y => (divisorSumRestrict X V.unop).toAddMonoidHom.comp
        (C.div.comp (DFinsupp.singleAddHom
          (fun y => Additive (X.codimOneResidueField hX y)ˣ) y.1)))
  naturality U V i := ModuleCat.hom_ext <| by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, residuePresheaf, divisorPresheaf]
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    refine congrArg _ (LinearMap.ext fun s => ?_)
    induction s using DFinsupp.induction with
    | h0 => simp only [map_zero]
    | ha y f s _ _ ih =>
      rw [map_add, map_add, ih]
      congr 1
      simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, residueSumOnRestrict,
        AddMonoidHom.mk'_apply, DFinsupp.sumAddHom_single, AddMonoidHom.comp_apply,
        DFinsupp.singleAddHom_apply, LinearMap.toAddMonoidHom_coe]
      by_cases hy : y.1.1 ∈ V.unop
      · erw [DFinsupp.comapDomain_single _ _
          (⟨y.1, hy⟩ : {y : {z : X // coheight z = 1} // y.1 ∈ V.unop})]
        rw [DFinsupp.sumAddHom_single]
        exact Finsupp.ext fun _ => rfl
      · have h0 : DFinsupp.comapDomain
            (fun k : {y : {z : X // coheight z = 1} // y.1 ∈ V.unop} =>
              (⟨k.1, SetLike.le_def.1 i.unop.le k.2⟩ :
                {y : {z : X // coheight z = 1} // y.1 ∈ U.unop}))
            (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
            (DFinsupp.single (β := fun y : {y : {z : X // coheight z = 1} // y.1 ∈ U.unop} =>
              Additive (X.codimOneResidueField hX y.1)ˣ) y f) = 0 :=
          DFinsupp.ext fun k => DFinsupp.single_eq_of_ne fun h => hy (by rw [← h]; exact k.2)
        simp only [h0, map_zero]
        refine Finsupp.ext fun w => ?_
        show (0 : ℤ) = C.div (DFinsupp.single y.1 (ofMul (toMul f))) w.1
        exact (C.div_single_of_not y.1 w.1 (fun h => hy (h.mem_open V.unop.isOpen w.2)) _).symm

end WeightTwoMotivicComplex

end Complex

/-- `H²(X, ℤ_M(2)) = Ker(Res : K₂(Q(X)) → ∏_{Y ∈ X(1)} Q(Y)*)`, the classes with trivial tame
symbol along every prime divisor.
See more: Fock–Goncharov, Moduli spaces of local systems, §14, unnumbered, formulas (1.25).
Catalogue: qt-def-weight-two-motivic-cohomology. -/
noncomputable def weightTwoMotivicH2 : AddSubgroup (MilnorK2 X.functionField) :=
  (AddMonoidHom.pi fun y : {z : X // coheight z = 1} =>
    (@codimOneValuation X _ y.1 (hX y.1 y.2)).tameSymbolK2).ker

/-- `H²(X, ℚ_M(2)) = H²(X, ℤ_M(2)) ⊗ ℚ`.
See more: Fock–Goncharov, Moduli spaces of local systems, §14, unnumbered, formulas (1.25).
Catalogue: qt-def-weight-two-motivic-cohomology. -/
abbrev weightTwoMotivicH2Rat : Type u := ℚ ⊗[ℤ] X.weightTwoMotivicH2 hX

/-- See more: Fock–Goncharov, Moduli spaces of local systems, §14, unnumbered, formulas (1.25).
Catalogue: qt-def-weight-two-motivic-cohomology. -/
noncomputable def weightTwoMotivicH2.dlog (k : Type*) [Field k] [Algebra k X.functionField] :
    X.weightTwoMotivicH2 hX →+ ⋀[X.functionField]^2 Ω[X.functionField⁄k] :=
  (MilnorK2.regulator k X.functionField).comp (X.weightTwoMotivicH2 hX).subtype

end AlgebraicGeometry.Scheme
