import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Skeleton

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

/-- The `m`th shift `shₘX`: `(shₘX)ₙ = X_{m+n}`, `Σₙ` acting by restriction along
`1 + - : Σₙ → Σ_{m+n}` (`blockSum m n (1, γ)`), structure maps `σ_{m+n}` reindexed.
See more: Schwede, Symmetric spectra, Example 1.3.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shift (X : SymmetricSpectrum C) (m : ℕ) : SymmetricSpectrum C where
  X n := X.X (m + n)
  act n := (X.act (m + n)).comp ((Equiv.Perm.blockSum m n).comp (MonoidHom.inr _ _))
  σ n := X.σ (m + n)
  σ_boundary n := X.σ_boundary (m + n)
  equivariant n p γ τ k w := by
    show (toLevel C k).map (X.act (m + n) (Equiv.Perm.blockSum m n (1, γ))).hom ≫
        iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k p
          (fun i => w (τ.symm i)) =
      iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k p w ≫
        (toLevel C k).map (X.act (m + (n + p))
          (Equiv.Perm.blockSum m (n + p) (1, Equiv.Perm.blockSum n p (γ, τ)))).hom
    have hσ : ∀ {a b : ℕ}, a = b →
        ∀ (f : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X a))
          (g : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X b)), HEq f g → ∀ t,
        HEq (f ≫ levelHom ((X.σ a).app k t)) (g ≫ levelHom ((X.σ b).app k t)) := by
      rintro a b rfl f g h t; cases h; rfl
    have hit : ∀ (p : ℕ) (w : Fin p → (Δ[1] : SSet.{v}).obj k),
        HEq (iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k p w)
          (iterStructureMap X.σ (m + n) k p w) := by
      intro p
      induction p with
      | zero => intro w; exact HEq.rfl
      | succ p ih => intro w; exact hσ (Nat.add_assoc m n p).symm _ _ (ih _) _
    have hleft : ∀ {a b : ℕ}, a = b →
        ∀ (e : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X (m + n)))
          (f : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X a))
          (g : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X b)), HEq f g →
        HEq (e ≫ f) (e ≫ g) := by
      rintro a b rfl e f g h; cases h; rfl
    have hact : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)),
        (∀ i, (g' (Fin.cast h i) : ℕ) = g i) →
        ∀ (f : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X a))
          (f' : Quiver.Hom (V := EnrichedLevel C k) (X.X (m + n)) (X.X b)), HEq f f' →
        HEq (f ≫ (toLevel C k).map (X.act a g).hom) (f' ≫ (toLevel C k).map (X.act b g').hom) := by
      rintro a b rfl g g' hg f f' h; cases h
      obtain rfl : g' = g := Equiv.ext fun i => Fin.ext (hg i)
      rfl
    have bL : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin a),
        Equiv.Perm.blockSum a b (g, g') (Fin.castAdd b j) = Fin.castAdd b (g j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    have bR : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin b),
        Equiv.Perm.blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
    refine eq_of_heq ((hleft (Nat.add_assoc m n p).symm _ _ _ (hit p _)).trans
      ((heq_of_eq (X.equivariant (m + n) p (Equiv.Perm.blockSum m n (1, γ)) τ k w)).trans
      (hact (Nat.add_assoc m n p) _ _ (fun i => ?_) _ _ (hit p w).symm)))
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.castAdd p (Fin.castAdd n l)) =
          Fin.castAdd (n + p) l from Fin.ext rfl]
        simp only [bL, Fin.val_castAdd, Equiv.Perm.one_apply]
      · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.castAdd p (Fin.natAdd m l)) =
          Fin.natAdd m (Fin.castAdd p l) from Fin.ext rfl]
        simp only [bL, bR, Fin.val_castAdd, Fin.val_natAdd]
    · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.natAdd (m + n) l) =
        Fin.natAdd m (Fin.natAdd n l) from Fin.ext (Nat.add_assoc m n l)]
      simp only [bR, Fin.val_natAdd]
      omega

/-- The `Σₘ`-action on `shₘX` through the shifted coordinates: `τ ∈ Σₘ` acts on
`(shₘX)ₙ = X_{m+n}` by restriction along `- + 1 : Σₘ → Σ_{m+n}` (`blockSum m n (τ, 1)`).
See more: Schwede, Symmetric spectra, Example 1.3.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shiftAct (X : SymmetricSpectrum C) (m : ℕ) :
    Equiv.Perm (Fin m) →* ((n : ℕ) → Aut ((X.shift m).X n)) :=
  MonoidHom.pi fun n => (X.act (m + n)).comp ((Equiv.Perm.blockSum m n).comp (MonoidHom.inl _ _))

variable (C) in
/-- The shift functor `shₘ : SpC ⥤ SpC`: `X ↦ shₘX` on objects, `f ↦ (f_{m+n})ₙ` on morphisms.
See more: Schwede, Symmetric spectra, Example 1.3.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shiftFunctor (m : ℕ) : SymmetricSpectrum C ⥤ SymmetricSpectrum C where
  obj X := X.shift m
  map {X Y} f := show Hom (X.shift m) (Y.shift m) from
    ⟨fun n => Hom.app f (m + n), fun n γ => Hom.act f (m + n) (Equiv.Perm.blockSum m n (1, γ)),
      fun n => Hom.σ f (m + n)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The symmetric function spectrum `Hom_C(X, Y)`: a symmetric spectrum of simplicial sets with
levels `Hom_C(X, Y)ₙ ≅ map_C(X, shⁿY)` (based at the zero family), `Σₙ` acting through its action
on `shⁿY`, and structure maps `f ∧ t ↦ (fₖ ≫ σ_{n+k}(t) ≫ (1 × χ_{k,1}))ₖ`, the adjoint of
`map_C(X, shⁿY) → map_C(X, Ω shⁿ⁺¹Y)` induced by `λ : shⁿY ∧ S¹ → sh(shⁿY) = shⁿ⁺¹Y` (Example
I.3.38), read on `j`-simplices in `C_j`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
structure FunctionSpectrum [PointedSimplicialCategory C] (X Y : SymmetricSpectrum C) where
  obj : SSet.SymmetricSpectrum.{v}
  levelIso : ∀ n, obj.X n ≅ mappingSpace X (Y.shift n)
  base : ∀ n, obj.base n ≫ (levelIso n).hom = mappingSpacePoint X (Y.shift n)
  act : ∀ n γ j (x : (obj.X n).obj j) k,
    ((levelIso n).hom.app j ((obj.act n γ).hom.app j x)).1 k =
      ((levelIso n).hom.app j x).1 k ≫ (toLevel C j).map (Y.shiftAct n γ k).hom
  σ : ∀ n j (x : (obj.X n).obj j) (t : (Δ[1] : SSet.{v}).obj j) k,
    ((levelIso (n + 1)).hom.app j ((obj.σ n).app j ⟨x, t⟩)).1 k =
      ((levelIso n).hom.app j x).1 k ≫ levelHom (C := C) ((Y.σ (n + k)).app j t) ≫
        (toLevel C j).map ((Y.act (n + (k + 1)) (Equiv.Perm.blockSum n (k + 1)
          (1, Equiv.Perm.blockShuffle k 1))).hom ≫
            eqToHom (congrArg Y.X (show n + (k + 1) = n + 1 + k by omega)))

/-- See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def FunctionSpectrum.IsComposition [PointedSimplicialCategory C] {X Y Z : SymmetricSpectrum C}
    (G : FunctionSpectrum Y Z) (F : FunctionSpectrum X Y) (H : FunctionSpectrum X Z)
    (b : SSet.SymmetricSpectrum.Bimorphism G.obj F.obj H.obj) : Prop :=
  ∀ p q j (g : (G.obj.X p).obj j) (f : (F.obj.X q).obj j) k,
    ((H.levelIso (p + q)).hom.app j ((b.b p q (p + q) rfl).app j ⟨g, f⟩)).1 k =
      ((F.levelIso q).hom.app j f).1 k ≫ ((G.levelIso p).hom.app j g).1 (q + k) ≫
        (toLevel C j).map (eqToHom (congrArg Z.X (Nat.add_assoc p q k).symm))

/-- The unit `S → Hom_C(X, X)` of Example 1.18 in level `0`: a vertex of `Hom_C(X, X)₀` which, read
through the level isomorphism, is the identity family `Xₖ = X_{0+k}` (in level `1` the unit is
then `σ₀(ι₀, −)`, forced by the structure maps).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def FunctionSpectrum.IsUnit [PointedSimplicialCategory C] {X : SymmetricSpectrum C}
    (F : FunctionSpectrum X X) (u : 𝟙_ SSet.{v} ⟶ F.obj.X 0) : Prop :=
  ∀ j k, ((F.levelIso 0).hom.app j (u.app j PUnit.unit)).1 k =
    (toLevel C j).map (eqToHom (congrArg X.X (Nat.zero_add k).symm))

variable (C) in
/-- Level equivalences: `f` with every `fₙ`, forgetting the `Σₙ`-action, a weak equivalence of `C`.
See more: Schwede, Symmetric spectra, Definition 2.1.
Catalogue: ht-def-level-equivalence-5. -/
def levelEquivalences [CategoryWithWeakEquivalences C] : MorphismProperty (SymmetricSpectrum C) :=
  fun _ _ f => ∀ n, weakEquivalences C (Hom.app f n)

variable (C) in
/-- Flat cofibrations: `f : X → Y` with every latching morphism
`νₙf : Xₙ ∪_{LₙX} LₙY = (F^{n-1}[f])ₙ → Yₙ`, forgetting the `Σₙ`-action, a cofibration of `C`.
See more: Schwede, Symmetric spectra, Definition 2.1.
Catalogue: ht-def-flat-cofibration-3. -/
def flatCofibrations [PointedSimplicialCategory C] [HasPushouts (SymmetricSpectrum C)]
    [∀ k, (ev C k).IsRightAdjoint] [CategoryWithCofibrations C] :
    MorphismProperty (SymmetricSpectrum C) :=
  fun _ _ f => ∀ n, cofibrations C (relativeLatchingMap f n).hom

end CategoryTheory.SimplicialCategory.SymmetricSpectrum
