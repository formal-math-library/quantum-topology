/-
The values at the standard embeddings of planes, read as words in the tensor product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesMor
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripMultiplication
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.WholeUnitLaws

/-!
# Readings at embeddings of planes

A reading of the value at a morphism moves along isotopies, and readings at two morphisms of
planes give one at the composite, naturally in isotopies of both.  So the comparisons at the round
generators, moved along the comparisons of the two halves with the half-planes, read the values
at the multiplication and unit of planes and at these beside a kept plane.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.castRead`, `moveRead`: readings moved.
* `ValComparison.planesComp`: the reading at a composite.
* `mulRead`, `unitRead`, `ValComparison.mulRightRead`, `mulLeftRead`, `unitLeftRead`,
  `ValComparison.unitRightRead`: the standard embeddings.

## Main results

* `moveRead_trans`, `moveRead_congr`, `ValComparison.planesComp_move`.
-/

universe w v u u₀

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m n r : ℕ}

/-- A reading at an equal morphism. -/
def castRead {f g : Mor m n} (e : f = g) {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨g⟩ ≅ L) : (Val σ m n).obj ⟨f⟩ ≅ L :=
  eqToIso (congrArg (fun c => (Val σ m n).obj ⟨c⟩) e) ≪≫ a

theorem castRead_rfl {f : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨f⟩ ≅ L) : castRead (σ := σ) rfl a = a :=
  Iso.refl_trans a

theorem castRead_castRead {f g h : Mor m n} (e : f = g) (e' : g = h)
    {L : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ m n).obj ⟨h⟩ ≅ L) :
    castRead e (castRead e' a) = castRead (e.trans e') a := by
  subst e e'
  rw [castRead_rfl, castRead_rfl]

/-- A reading moved back along an isotopy. -/
def moveRead {f g : Mor m n} (γ : Path f g) {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨g⟩ ≅ L) : (Val σ m n).obj ⟨f⟩ ≅ L :=
  (Val σ m n).mapIso (asIso (pathClass γ)) ≪≫ a

theorem moveRead_app {f g : Mor m n} (γ : Path f g) {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨g⟩ ≅ L) (x : Fin m → A) :
    (moveRead γ a).hom.app x = ((Val σ m n).map (X := ⟨f⟩) (Y := ⟨g⟩)
      (Path.Homotopic.Quotient.mk γ)).app x ≫ a.hom.app x :=
  rfl

/-- Moving twice is moving along the concatenation. -/
theorem moveRead_trans {f g h : Mor m n} (γ : Path f g) (δ : Path g h)
    {L : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ m n).obj ⟨h⟩ ≅ L) :
    moveRead γ (moveRead δ a) = moveRead (γ.trans δ) a :=
  Iso.ext (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ a.hom) ((Val σ m n).map_comp (pathClass γ) (pathClass δ)).symm)))

/-- Moving depends on the class of the isotopy only. -/
theorem moveRead_congr {f g : Mor m n} {γ δ : Path f g} (h : pathClass γ = pathClass δ)
    {L : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ m n).obj ⟨g⟩ ≅ L) :
    moveRead γ a = moveRead δ a :=
  Iso.ext (congrArg (fun c => (Val σ m n).map c ≫ a.hom) h)

theorem moveRead_refl {f : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨f⟩ ≅ L) : moveRead (Path.refl f) a = a :=
  Iso.ext ((congrArg (· ≫ a.hom) ((Val σ m n).map_id ⟨f⟩)).trans (Category.id_comp _))

/-- Moving along isotopies through equal morphisms. -/
theorem moveRead_castRead {f g f' g' : Mor m n} (γ : Path f g) (γ' : Path f' g')
    (h : ∀ t, γ t = γ' t) (e : f = f') (e' : g = g') {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨g'⟩ ≅ L) :
    moveRead γ (castRead e' a) = castRead e (moveRead γ' a) := by
  subst e e'
  obtain rfl : γ = γ' := Path.ext (funext h)
  rw [castRead_rfl, castRead_rfl]

/-- An isotopy of morphisms of planes as one of morphisms of half planes. -/
abbrev planesPath {φ φ' : planes.{u₀} m ⟶ planes.{u₀} n} (γ : Path φ φ') :
    Path (planesMor φ) (planesMor φ') :=
  γ.map planesMor.continuous

/-- Equal classes of isotopies of planes give equal classes of their translations. -/
theorem pathClass_planesPath_comp {a b b' c : planes.{u₀} m ⟶ planes.{u₀} n} {p : Path a b}
    {q : Path b c} {p' : Path a b'} {q' : Path b' c}
    (h : pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q') :
    pathClass ((planesPath p).trans (planesPath q)) =
      pathClass ((planesPath p').trans (planesPath q')) := by
  have h' := congrArg ((FundamentalGroupoid.map planesMor.{u₀}).map) h
  rw [Functor.map_comp, Functor.map_comp] at h'
  rw [pathClass_trans, pathClass_trans]
  exact h'

/-- A renumbering configuration is a renumbering. -/
theorem ofConfig_relabel (τ : Equiv.Perm (Fin r)) :
    Mor.ofConfig (DiscConfiguration.relabel τ) = relabelMor τ :=
  Mor.ext rfl fun i j h₁ h₂ z => by
    refine (Mor.disc_ofConfig _ i j h₁ z).trans (Eq.trans (congrArg toDisc.symm (Subtype.ext ?_))
      (Mor.disc_inert (fun i => some (τ i)) (Mor.isInert_equiv τ) h₂ z).symm)
    show (0 : ℂ) + 1 * (z : ℂ) = z
    ring

/-- The reading at a configuration of round discs. -/
def configRead (c : DiscConfiguration m n) {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨Mor.ofConfig c⟩ ≅ L) :
    (Val σ m n).obj ⟨planesMor (configHom.{u₀} c)⟩ ≅ L :=
  castRead (planesMor_spreadConfig c) a

variable (σ ψ)

/-- The reading at a renumbering of planes. -/
def relabelRead (τ : Equiv.Perm (Fin r)) :
    (Val σ r r).obj ⟨planesMor (configHom.{u₀} (DiscConfiguration.relabel τ))⟩ ≅
      inertLabel (fun i => some (τ i)) (Mor.isInert_equiv τ) :=
  configRead _ (castRead (ofConfig_relabel τ) (relabelAtMor σ ψ τ))

/-- The reading at the multiplication of planes. -/
def mulRead : (Val σ 2 1).obj ⟨planesMor mulMap.toHom.{u₀}⟩ ≅ DiscTuple.merge A 0 :=
  moveRead (planesPath pairBack) (configRead _ (mergeAt σ ψ 0))

/-- The reading at the unit of planes. -/
def unitRead : (Val σ 0 1).obj ⟨planesMor unitMap.toHom.{u₀}⟩ ≅ DiscTuple.addUnit A 0 :=
  castRead (congrArg planesMor (congrArg PlanesEmbedding.toHom spreadConfig_drop_zero).symm)
    (configRead _ (dropAt σ ψ 0))

/-- The reading at a morphism of planes that picks. -/
def pickRead {φ : planes.{u₀} l ⟶ planes.{u₀} m} (q : Fin l → Option (Fin m))
    (h : Mor.IsInert q) (e : planesMor φ = Mor.inert q h) :
    (Val σ l m).obj ⟨planesMor φ⟩ ≅ inertLabel q h :=
  castRead e (inertAt σ ψ q h)

end FactorizationHomology.Bridge.HalfPlane

namespace FactorizationHomology.Bridge

open Disk2Op

theorem besideEmbedding_pairFamily_zero :
    besideEmbedding 1 (pairFamily 0) = spreadConfig (Canon.DiscConfiguration.pair 1) := by
  rw [pairFamily_zero]
  refine (spreadConfig_beside (r := 1) _ (Canon.DiscConfiguration.pair 1) (fun i h => ?_)
    fun i h => ?_).symm
  · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩
  · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩

/-- The comparison of the multiplication of the first two of three planes with the halves,
backwards. -/
def mulLeftBack : Path mulLeftMap.toHom.{u₀}
    ((configHom (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1)) :=
  (tamePath ((isTame_besideEmbedding 1 isTame_pairFamily).comp_right
      unitInterval.continuous_symm)).cast
    (by simp only [unitInterval.symm_zero, pairFamily_one, besideEmbedding_one_mulMap])
    (by simp only [unitInterval.symm_one, besideEmbedding_pairFamily_zero]; rfl)

/-- The comparison of the multiplication of the last two of three planes with the halves,
backwards. -/
def mulRightBack : Path mulRightMap.toHom.{u₀}
    ((configHom (s := 3) (r := 3)) (Canon.DiscConfiguration.relabel (Canon.rotateThree 0)) ≫
      (configHom (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1) ≫
        (configHom (s := 2) (r := 2)) (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))) :=
  (tamePath (H := fun t => besideRight (pairFamily (unitInterval.symm t)))
    (((isTame_const _).comp ((isTame_besideEmbedding 1 isTame_pairFamily).comp
      (isTame_const _))).comp_right unitInterval.continuous_symm)).cast
    (by simp only [unitInterval.symm_zero, pairFamily_one, besideRight_mulMap])
    (by
      simp only [unitInterval.symm_one, besideRight, besideEmbedding_pairFamily_zero,
        PlanesEmbedding.toHom_comp]
      rfl)

end FactorizationHomology.Bridge

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m n p : ℕ}

variable (σ ψ) in
/-- The reading at the multiplication of the first two of three planes. -/
def mulLeftRead : (Val σ 3 2).obj ⟨planesMor mulLeftMap.toHom.{u₀}⟩ ≅ DiscTuple.merge A 1 :=
  moveRead (planesPath mulLeftBack) (configRead _ (mergeAt σ ψ 1))

variable (σ ψ) in
/-- The reading at the unit put on the left. -/
def unitLeftRead : (Val σ 1 2).obj ⟨planesMor unitLeftMap.toHom.{u₀}⟩ ≅ DiscTuple.addUnit A 1 :=
  castRead (congrArg planesMor (congrArg PlanesEmbedding.toHom spreadConfig_drop_one).symm)
    (configRead _ (dropAt σ ψ 1))

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The reading at a composite of morphisms of planes. -/
def planesComp {φ : planes.{u₀} l ⟶ planes.{u₀} m} {χ : planes.{u₀} m ⟶ planes.{u₀} n}
    {θ : planes.{u₀} l ⟶ planes.{u₀} n} {L : (Fin l → A) ⥤ (Fin m → A)}
    {M : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ l m).obj ⟨planesMor φ⟩ ≅ L)
    (b : (Val σ m n).obj ⟨planesMor χ⟩ ≅ M) (e : φ ≫ χ = θ) :
    (Val σ l n).obj ⟨planesMor θ⟩ ≅ L ⋙ M :=
  castRead ((congrArg planesMor e.symm).trans (planesMor_comp φ χ)) (V.readComp a b)

/-- The reading at a composite, from casts of readings. -/
theorem planesComp_castRead {φ : planes.{u₀} l ⟶ planes.{u₀} m}
    {χ : planes.{u₀} m ⟶ planes.{u₀} n} {θ : planes.{u₀} l ⟶ planes.{u₀} n}
    {f : Mor l m} {g : Mor m n} (hf : planesMor φ = f) (hg : planesMor χ = g)
    {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ l m).obj ⟨f⟩ ≅ L) (b : (Val σ m n).obj ⟨g⟩ ≅ M) (e : φ ≫ χ = θ) :
    V.planesComp (castRead hf a) (castRead hg b) e =
      castRead ((congrArg planesMor e.symm).trans
        ((planesMor_comp φ χ).trans (congrArg₂ Mor.comp hf hg))) (V.readComp a b) := by
  subst hf hg
  rw [castRead_rfl, castRead_rfl]
  rfl

/-- Readings at composites are associative. -/
theorem readComp_readComp {f : Mor l m} {g : Mor m n} {h : Mor n p}
    {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    {N : (Fin n → A) ⥤ (Fin p → A)} (a : (Val σ l m).obj ⟨f⟩ ≅ L)
    (b : (Val σ m n).obj ⟨g⟩ ≅ M) (c : (Val σ n p).obj ⟨h⟩ ≅ N) :
    V.readComp (V.readComp a b) c =
      castRead (Mor.comp_assoc f g h) (V.readComp a (V.readComp b c)) := by
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  refine (V.readComp_assoc a b c x).trans ?_
  simp only [castRead, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app]

/-- Readings at composites are natural in isotopies of the first morphism. -/
theorem readComp_moveRead_left {f f' : Mor l m} (γ : Path f f') {g : Mor m n} {h h' : Mor l n}
    (e : h = f.comp g) (e' : h' = f'.comp g) (P : Path h h') (hP : ∀ t, P t = (γ t).comp g)
    {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ l m).obj ⟨f'⟩ ≅ L) (b : (Val σ m n).obj ⟨g⟩ ≅ M) :
    moveRead P (castRead e' (V.readComp a b)) =
      castRead e (V.readComp (moveRead γ a) b) := by
  subst e e'
  obtain rfl : P = γ.map (Mor.postMap g).continuous := Path.ext (funext hP)
  rw [castRead_rfl, castRead_rfl]
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  have key := congr_app (V.comp_left γ g) x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at key
  refine (congrArg (_ ≫ ·) (V.readComp_app a b x)).trans
    (((reassoc_of% key) _).trans ?_)
  refine Eq.trans ?_ (V.readComp_app (moveRead γ a) b x).symm
  rw [moveRead_app, Functor.map_comp, Category.assoc]

/-- Readings at composites are natural in isotopies of the second morphism. -/
theorem readComp_moveRead_right {f : Mor l m} {g g' : Mor m n} (δ : Path g g') {h h' : Mor l n}
    (e : h = f.comp g) (e' : h' = f.comp g') (P : Path h h') (hP : ∀ t, P t = f.comp (δ t))
    {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ l m).obj ⟨f⟩ ≅ L) (b : (Val σ m n).obj ⟨g'⟩ ≅ M) :
    moveRead P (castRead e' (V.readComp a b)) =
      castRead e (V.readComp a (moveRead δ b)) := by
  subst e e'
  obtain rfl : P = δ.map (Mor.preMap f).continuous := Path.ext (funext hP)
  rw [castRead_rfl, castRead_rfl]
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  have key := congr_app (V.comp_right f δ) x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at key
  have nat := ((Val σ m n).map (X := ⟨g⟩) (Y := ⟨g'⟩)
    (Path.Homotopic.Quotient.mk δ)).naturality (a.hom.app x)
  refine (congrArg (_ ≫ ·) (V.readComp_app a b x)).trans
    (((reassoc_of% key) _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (V.readComp_app a (moveRead δ b) x).symm))
  exact ((reassoc_of% nat) _).symm

/-- Readings at composites of morphisms of planes are natural in isotopies of both. -/
theorem planesComp_move {φ φ' : planes.{u₀} l ⟶ planes.{u₀} m}
    {χ χ' : planes.{u₀} m ⟶ planes.{u₀} n} {θ θ' : planes.{u₀} l ⟶ planes.{u₀} n}
    (γ : Path φ φ') (δ : Path χ χ') (P : Path θ θ') (hP : ∀ t, P t = γ t ≫ δ t)
    (e : φ ≫ χ = θ) (e' : φ' ≫ χ' = θ') {L : (Fin l → A) ⥤ (Fin m → A)}
    {M : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L)
    (b : (Val σ m n).obj ⟨planesMor χ'⟩ ≅ M) :
    moveRead (planesPath P) (V.planesComp a b e') =
      V.planesComp (moveRead (planesPath γ) a) (moveRead (planesPath δ) b) e := by
  subst e e'
  have hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{u₀} false)
      (Surface.continuous_comp.{u₀} false)) := fun X Y Z =>
    OperadicNerve.Fam.continuous_comp_hom X Y Z
  let P₁ := pathPostcomp hC γ χ (rfl : φ ≫ χ = _) rfl
  let P₂ := pathPrecomp hC φ' δ (rfl : φ' ≫ χ = _) rfl
  have hh : Path.Homotopic.Quotient.mk P = Path.Homotopic.Quotient.mk (P₁.trans P₂) := by
    have h₀ : Path.Homotopic ((γ.prod δ).map (hC _ _ _))
        (((γ.prod (Path.refl χ)).trans ((Path.refl φ').prod δ)).map (hC _ _ _)) := by
      refine Path.Homotopic.map ?_ ⟨_, hC _ _ _⟩
      rw [Path.trans_prod_eq_prod_trans]
      exact (Path.Homotopic.symm
        ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ) (Path.Homotopy.reflTrans δ)⟩)
    rw [Path.map_trans] at h₀
    obtain rfl : P = (γ.prod δ).map (hC _ _ _) := Path.ext (funext hP)
    exact Path.Homotopic.Quotient.eq.2 h₀
  have hc : pathClass (planesPath P) =
      pathClass ((planesPath P₁).trans (planesPath P₂)) := by
    refine (congrArg ((FundamentalGroupoid.map planesMor.{u₀}).map (X := ⟨φ ≫ χ⟩)
      (Y := ⟨φ' ≫ χ'⟩)) (hh : pathClass P = pathClass (P₁.trans P₂))).trans ?_
    exact congrArg (fun q => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q))
      (Path.map_trans P₁ P₂ planesMor.continuous)
  rw [moveRead_congr hc, ← moveRead_trans]
  simp only [planesComp]
  rw [V.readComp_moveRead_right (planesPath δ) (h := planesMor (φ' ≫ χ)) (planesMor_comp φ' χ)
      _ (planesPath P₂) (fun t => planesMor_comp φ' (δ t)) a b,
    V.readComp_moveRead_left (planesPath γ) (g := planesMor χ) (h := planesMor (φ ≫ χ))
      (planesMor_comp φ χ) _ (planesPath P₁) (fun t => planesMor_comp (γ t) χ) a _]

/-- The reading at the multiplication of the last two of three planes. -/
def mulRightRead : (Val σ 3 2).obj ⟨planesMor mulRightMap.toHom.{u₀}⟩ ≅
    inertLabel _ (Mor.isInert_equiv (rotateThree 0)) ⋙ DiscTuple.merge A 1 ⋙
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) :=
  moveRead (planesPath mulRightBack) (V.planesComp (relabelRead σ ψ (rotateThree 0))
    (V.planesComp (configRead _ (mergeAt σ ψ 1)) (relabelRead σ ψ (swapFirst 0)) rfl) rfl)

/-- The reading at the unit put on the right. -/
def unitRightRead : (Val σ 1 2).obj ⟨planesMor unitRightMap.toHom.{u₀}⟩ ≅
    DiscTuple.addUnit A 1 ⋙ inertLabel _ (Mor.isInert_equiv (swapFirst 0)) :=
  V.planesComp (configRead _ (dropAt σ ψ 1)) (relabelRead σ ψ (swapFirst 0))
    ((PlanesEmbedding.toHom_comp _ _).symm.trans (congrArg PlanesEmbedding.toHom
      drop_one_comp_swap))

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
