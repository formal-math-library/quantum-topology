import Canon.LanglandsStatement.Hecke.Stack.Sanity
import Canon.LanglandsStatement.Hecke.Twist
import Canon.LanglandsStatement.SquareRootGerbe.Sanity
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.LanglandsTheory.HalfTwist.TrivialisedSheaves
import Canon.Lemmas.LanglandsStatement.HeckeTwist.FixedFactor
import Canon.Lemmas.LanglandsStatement.HeckeTwist.TrivialFactor
import Canon.Lemmas.LanglandsStatement.HeckeTwist.TwistedLine
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# Tests of the twists on the Hecke stack

The D-modules on a product half-twisted along the first factor are those half-twisted by the inverse
image of the line; on the product with the base they are the half-twisted D-modules.  For a
trivialised line all D-modules on the product are their inverse images, and some are invertible; the
structure sheaf is never one.

A pair of roots over a domain has the four pairs of signs as automorphisms.  Over `h'` the product
of the roots squares to the image of the squares; it lies over the modified bundle, which can differ
from the bundle over `h`.  There both signs become the sign of a root of `h'^*L`, along `h` only the
first is seen and along `r` only the second.  So D-modules half-twisted by `L` are twisted by both
lines along `h'`, not along `h`; tensored along `h` with those half-twisted by `ρ` along `r` they
are.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry SSet InfinityCat
open scoped TensorProduct
open Prestack (structureSheaf)

namespace LanglandsStatement.HeckeTwistSanity

open SatakeTheory.Tori (prodLine)
open rootPairs (fstRoot sndRoot pointIso homFst homSnd)

/-- The D-modules on a prestack. -/
abbrev DModule {k : Type u} [CommRing k] [Algebra ℚ k] (Y : ClassicalPrestack k) : Type (u + 1) :=
  (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌

section DModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : ClassicalPrestack k}

/-- The inverse image of a D-module. -/
abbrev inverseImage (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (S : DModule Z) : DModule Y :=
  (ClassicalPrestack.dmodPullback F).app _ S

theorem inverseImage_comp {Z' : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) (S : DModule Z') :
    inverseImage F (inverseImage G S) = inverseImage (F.comp G) S :=
  (congrArg (fun f => f.app _ S) (Prestack.underlyingPullback_comp
    (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G))).symm

/-- A D-module is invertible: its tensor product with another is the structure sheaf. -/
def IsInvertible (S : DModule Y) : Prop :=
  ∃ S' : DModule Y, IsTensorOf (Prestack.qcohProj _) ![S.1, S'.1] (structureSheaf Y.deRham).1

end DModule

section HalfTwistedProd

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- The structure sheaf is not half-twisted, as soon as there is a root over a non-zero algebra:
the sign of the root fixes it. -/
theorem structureSheaf_notMem_halfTwistedProd (P : ((squareRootGerbe L).prod T).obj)
    [Nontrivial (((squareRootGerbe L).prod T).p.obj P)] :
    structureSheaf ((squareRootGerbe L).prod T).deRham ∉ (halfTwistedProd L T).obj (op ⦋0⦌) := by
  have h := dmodPullback_notMem_halfTwistedProd L T P
    (BasePoint.isTensorOf_structureSheaf (n := 2) _ ![_, _] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (BasePoint.isTensorOf_structureSheaf (n := 0) _ ![] fun i => i.elim0)
  rwa [show (ClassicalPrestack.dmodPullback (squareRootGerbeProdProj L T)).app _
    (structureSheaf (W.prod T).deRham) = structureSheaf _ from
      Prestack.underlyingPullback_structureSheaf _] at h

/-- The D-modules on the product half-twisted along the first factor are those half-twisted by the
inverse image of the line. -/
theorem exists_iso_mem_halfTwisted_iff :
    ∃ (F : (squareRootGerbe (prodLine L T)).toBasedCategory ⥤ᵇ
        ((squareRootGerbe L).prod T).toBasedCategory)
      (G : ((squareRootGerbe L).prod T).toBasedCategory ⥤ᵇ
        (squareRootGerbe (prodLine L T)).toBasedCategory),
      F.comp G = BasedFunctor.id _ ∧ G.comp F = BasedFunctor.id _ ∧
        ∀ S, S ∈ (halfTwistedProd L T).obj (op ⦋0⦌) ↔
          inverseImage F S ∈ (halfTwisted (prodLine L T)).obj (op ⦋0⦌) := by
  refine ⟨SatakeTheory.Tori.gerbeToProd L T, SatakeTheory.Tori.prodToGerbe L T, rfl, rfl, fun S =>
    ⟨fun hS => range_dmodPullback_negatedSheaves_le _ (fun _ he => automorphismLoops_image _
      (fun _ => rfl) he) _ ⟨⟨S, hS⟩, rfl⟩, fun hS => ?_⟩⟩
  refine range_dmodPullback_negatedSheaves_le (SatakeTheory.Tori.prodToGerbe L T) (fun _ he =>
    automorphismLoops_image _ (fun _ => rfl) he) _ ⟨⟨_, hS⟩, ?_⟩
  exact (inverseImage_comp _ _ S).trans
    (congrArg (fun f => f.app _ S) (SatakeTheory.Tori.dmodPullback_id _))

/-- On the product with the base these are the half-twisted D-modules: inverse image is an
equivalence. -/
theorem exists_isEquivalence_halfTwistedProd_base :
    ∃ Φ : (halfTwisted L : SSet.{u + 1}) ⟶
        (halfTwistedProd L (ClassicalPrestack.base k) : SSet.{u + 1}),
      Φ ≫ (halfTwistedProd L _).ι = (halfTwisted L).ι ≫
          ClassicalPrestack.dmodPullback (ClassicalPrestack.fiberProductFst _ _) ∧
        IsEquivalence Φ :=
  ⟨_, Subcomplex.lift_ι _ _, isEquivalence_halfTwistedFst L isPointEquivalence_base⟩

/-- For a trivialised line every D-module on the product is the inverse image, along one section of
the gerbe, of a half-twisted one. -/
theorem exists_section_halfTwistedProd {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} {L : StackLine W} (T : ClassicalPrestack k)
    (t : StackLine.Iso (StackLine.trivial W) L) :
    ∃ s : (W.prod T).toBasedCategory ⥤ᵇ ((squareRootGerbe L).prod T).toBasedCategory,
      s.comp (squareRootGerbeProdProj L T) = BasedFunctor.id _ ∧
        ∀ M : DModule (W.prod T), ∃ S ∈ (halfTwistedProd L T).obj (op ⦋0⦌),
          ∃ r : Edge (inverseImage s S) M, IsInvertibleEdge _ r.edge := by
  let t' : StackLine.Iso (StackLine.trivial (W.prod T)) (prodLine L T) :=
    ⟨fun a => t.app a.fst, fun f x => t.naturality f.fst x⟩
  refine ⟨(sqrtSection t').comp (SatakeTheory.Tori.gerbeToProd L T), rfl, fun M => ?_⟩
  obtain ⟨F, r, hF, hr⟩ := LanglandsTheory.exists_halfTwisted_sqrtSection t' M
  refine ⟨inverseImage (SatakeTheory.Tori.prodToGerbe L T) F,
    range_dmodPullback_negatedSheaves_le _ (fun _ he =>
      automorphismLoops_image _ (fun _ => rfl) he) _ ⟨⟨F, hF⟩, rfl⟩, ?_⟩
  have h : ((sqrtSection t').comp (SatakeTheory.Tori.gerbeToProd L T)).comp
      (SatakeTheory.Tori.prodToGerbe L T) = sqrtSection t' := rfl
  rw [inverseImage_comp, h]
  exact ⟨r, hr⟩

/-- For a trivialised line there is an invertible half-twisted D-module on the product. -/
theorem exists_isInvertible_mem_halfTwistedProd {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} {L : StackLine W} (T : ClassicalPrestack k)
    (t : StackLine.Iso (StackLine.trivial W) L) :
    ∃ S ∈ (halfTwistedProd L T).obj (op ⦋0⦌), IsInvertible S := by
  obtain ⟨S, S', hS, h⟩ := exists_isTensorOf_mem_halfTwistedProd t T
  exact ⟨S, hS, S', h⟩

end HalfTwistedProd

section Gerbe

/-- Over a domain an automorphism of a square root that fixes the point is a sign. -/
theorem root_eq_or_neg {k : Type u} [CommRing k] {W : ClassicalPrestack k} {L : StackLine W}
    {P : SquareRootPoint L} [IsDomain (W.p.obj P.point)] (f : P ⟶ P) (hf : f.point = 𝟙 P.point) :
    f = 𝟙 P ∨ f = negHom P := by
  let R := W.p.obj P.point
  let φ : P.root →ₗ[R] P.root :=
    { toFun := f.root, map_add' := map_add _, map_smul' := fun a x => by
        rw [f.root_smul, hf, W.p.map_id]
        rfl }
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective (R := R) (M := P.root)).2 φ
  have hc' : ∀ x, f.root x = c • x := fun x => (DFunLike.congr_fun hc x).symm
  have h2 : ∀ y : L.module P.point, (c * c) • y = y := by
    intro y
    obtain ⟨t, rfl⟩ := P.square_surjective y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      have h := f.map_square x z
      rw [hf, L.map_id, hc', hc'] at h
      simpa [mul_smul] using h.symm
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  have h1 : c * c = 1 := FaithfulSMul.eq_of_smul_eq_smul (α := L.module P.point) fun y =>
    (h2 y).trans (one_smul _ y).symm
  rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
  · exact Or.inl (SquareRootPoint.Hom.ext hf
      (AddMonoidHom.ext fun x => (hc' x).trans (one_smul _ x)))
  · exact Or.inr (SquareRootPoint.Hom.ext hf (AddMonoidHom.ext fun x =>
      (hc' x).trans (neg_one_smul _ x)))

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)

/-- Base change along the identity changes nothing. -/
theorem isEquivalence_heckeGerbeRoots_id : (heckeGerbeRoots L ρ r
    (BasedFunctor.id (pointsStack X ι).toBasedCategory)).toFunctor.IsEquivalence where
  faithful := ⟨fun {P Q} m n h => ClassicalPrestack.FiberProductPoint.Hom.ext h (by
    have hm := m.w
    have hn := n.w
    rw [show m.fst = n.fst from h, hn] at hm
    exact ((cancel_epi _).1 hm).symm)⟩
  full := ⟨fun {P Q} f => ⟨⟨f, P.iso.inv ≫ (heckeRootsPoints L ρ r).map f ≫ Q.iso.hom,
    (Iso.hom_inv_id_assoc P.iso _).symm⟩, rfl⟩⟩
  essSurj := ⟨fun P => ⟨⟨P, (heckeRootsPoints L ρ r).obj P, CategoryTheory.Iso.refl _,
    IsHomLift.id ((heckeRootsPoints L ρ r).w_obj P)⟩, ⟨CategoryTheory.Iso.refl _⟩⟩⟩

variable {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- Over a domain the automorphisms of a pair of roots that fix the modification are the four pairs
of signs. -/
theorem heckeGerbe_automorphism (P : (heckeGerbe L ρ r g).obj)
    [hP : IsDomain ((heckeGerbe L ρ r g).p.obj P)] (m : P ⟶ P)
    (h : (homFst m.fst).point = 𝟙 _) (hT : m.snd = 𝟙 _) :
    m = 𝟙 P ∨ m = heckeGerbeNegFst L ρ r g P ∨ m = heckeGerbeNegSnd L ρ r g P ∨
      m = heckeGerbeNegFst L ρ r g P ≫ heckeGerbeNegSnd L ρ r g P := by
  have h' : (homSnd m.fst).point = 𝟙 _ := by
    have w := rootPairs.comp_pointIso m.fst
    rw [h, Category.id_comp] at w
    exact (cancel_epi _).1 (w.symm.trans (Category.comp_id _).symm)
  have : IsDomain ((heckeStack X G ι).p.obj (fstRoot P.fst).point) := hP
  have : IsDomain ((heckeStack X G ι).p.obj (sndRoot P.fst).point) := rootPairs.base_eq P.fst ▸ hP
  have key : ∀ n : P ⟶ P, n.snd = 𝟙 _ → homFst m.fst = homFst n.fst →
      homSnd m.fst = homSnd n.fst → m = n := fun n hn h₁ h₂ =>
    ClassicalPrestack.FiberProductPoint.Hom.ext
      (ClassicalPrestack.FiberProductPoint.Hom.ext h₁ h₂) (hT.trans hn.symm)
  rcases root_eq_or_neg (homFst m.fst) h with h₁ | h₁ <;>
    rcases root_eq_or_neg (homSnd m.fst) h' with h₂ | h₂
  · exact Or.inl (key _ rfl h₁ h₂)
  · exact Or.inr (Or.inr (Or.inl (key _ rfl h₁ h₂)))
  · exact Or.inr (Or.inl (key _ rfl h₁ h₂))
  · exact Or.inr (Or.inr (Or.inr (key _ (Category.comp_id _) (h₁.trans (Category.comp_id _).symm)
      (h₂.trans (Category.id_comp _).symm))))

/-- Over `h`, negation of the first root is negation of the root of `L`. -/
theorem source_negFst (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeSource L ρ r g).map (heckeGerbeNegFst L ρ r g P) =
      prodNeg L T ((heckeGerbeSource L ρ r g).obj P) := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  exact SquareRootPoint.Hom.ext ((heckeSource X G ι).map_id _) (AddMonoidHom.ext fun _ => rfl)

/-- Over `h`, negation of the second root is the identity. -/
theorem source_negSnd (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeSource L ρ r g).map (heckeGerbeNegSnd L ρ r g P) = 𝟙 _ := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  exact SquareRootPoint.Hom.ext ((heckeSource X G ι).map_id _) (AddMonoidHom.ext fun _ => rfl)

/-- Over `r`, negation of the second root is negation of the root of `ρ`. -/
theorem local_negSnd (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeLocal L ρ r g).map (heckeGerbeNegSnd L ρ r g P) =
      negHom ((heckeGerbeLocal L ρ r g).obj P) := by
  exact SquareRootPoint.Hom.ext (r.map_id _) (AddMonoidHom.ext fun _ => rfl)

/-- Over `r`, negation of the first root is the identity. -/
theorem local_negFst (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeLocal L ρ r g).map (heckeGerbeNegFst L ρ r g P) = 𝟙 _ := by
  exact SquareRootPoint.Hom.ext (r.map_id _) (AddMonoidHom.ext fun _ => rfl)

variable (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
  (L.pullback (heckeModified X G ι)))

/-- Over `h'` a pair of roots gives a root at the modified bundle and keeps the point of `T`. -/
theorem target_obj (P : (heckeGerbe L ρ r g).obj) :
    ((heckeGerbeTarget L ρ r g φ).obj P).fst.point =
        (heckeModified X G ι).obj P.fst.fst.point ∧
      ((heckeGerbeTarget L ρ r g φ).obj P).snd = P.snd :=
  ⟨rfl, rfl⟩

/-- The square of the product of a root of `h^*L` and one of `r^*ρ`, as a root over `h'`, is the
image under `φ` of the product of their squares. -/
def ProductSquares (P : (heckeGerbe L ρ r g).obj) : Prop :=
  ∀ (a a' : (fstRoot P.fst).root) (c c' : (sndRoot P.fst).root),
    ((heckeGerbeTarget L ρ r g φ).obj P).fst.square
        (a ⊗ₜ (show transportModule (rootPairs.base_eq P.fst) (sndRoot P.fst).root from c))
        (a' ⊗ₜ (show transportModule (rootPairs.base_eq P.fst) (sndRoot P.fst).root from c')) =
      φ.app (fstRoot P.fst).point ((fstRoot P.fst).square a a' ⊗ₜ
        (ρ.pullback r).map (pointIso P.fst).inv ((sndRoot P.fst).square c c'))

/-- Over `h'` the product of the two roots squares to the image under `φ` of the product of their
squares. -/
theorem heckeGerbeTarget_square (P : (heckeGerbe L ρ r g).obj) : ProductSquares L ρ r g φ P :=
  fun _ _ _ _ => rfl

end Gerbe

section Twisted

variable {k : CommRingCat.{u}} [Algebra ℚ k] {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The structure sheaf is not twisted by both lines, as soon as there is a pair of roots over a
non-zero algebra. -/
theorem structureSheaf_notMem_heckeTwisted (P : (heckeGerbe L ρ r g).obj)
    [Nontrivial ((heckeGerbe L ρ r g).p.obj P)] :
    structureSheaf (heckeGerbe L ρ r g).deRham ∉ (heckeTwisted L ρ r g).obj (op ⦋0⦌) := by
  have h := dmodPullback_notMem_heckeTwisted L ρ r g P
    (BasePoint.isTensorOf_structureSheaf (n := 2) _ ![_, _] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (BasePoint.isTensorOf_structureSheaf (n := 0) _ ![] fun i => i.elim0)
  rwa [show (ClassicalPrestack.dmodPullback (heckeGerbeProj L ρ r g)).app _ (structureSheaf _) =
    structureSheaf _ from Prestack.underlyingPullback_structureSheaf _] at h

/-- The inverse image along the map over `h'` of a D-module half-twisted by `L` is twisted by both
lines. -/
theorem dmodPullback_target_mem
    (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
      (L.pullback (heckeModified X G ι)))
    {S : DModule ((squareRootGerbe L).prod T)} (hS : S ∈ (halfTwistedProd L T).obj (op ⦋0⦌)) :
    inverseImage (heckeGerbeTarget L ρ r g φ) S ∈ (heckeTwisted L ρ r g).obj (op ⦋0⦌) :=
  range_dmodPullback_heckeGerbeTarget_le L ρ r g φ _ ⟨⟨S, hS⟩, rfl⟩

/-- The tensor product of the inverse image along the map over `h` of a D-module half-twisted by `L`
and that along the map over `r` of one half-twisted by `ρ` is twisted by both lines. -/
theorem tensor_mem_heckeTwisted {F : DModule ((squareRootGerbe L).prod T)}
    (hF : F ∈ (halfTwistedProd L T).obj (op ⦋0⦌)) {M : DModule (squareRootGerbe ρ)}
    (hM : M ∈ (halfTwisted ρ).obj (op ⦋0⦌)) {S : DModule (heckeGerbe L ρ r g)}
    (hS : IsTensorOf (Prestack.qcohProj _) ![(inverseImage (heckeGerbeSource L ρ r g) F).1,
      (inverseImage (heckeGerbeLocal L ρ r g) M).1] S.1) :
    S ∈ (heckeTwisted L ρ r g).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => he.elim (fun he => ?_) fun he => ?_
  · exact isNegatedBy_of_isTensorOf_dmodPullback _ (local_negFst L ρ r g) hS he
      ((vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_negatedSheaves_le _ (fun _ he =>
        automorphismLoops_image _ (source_negFst L ρ r g) he) _ ⟨⟨F, hF⟩, rfl⟩) e he)
  · exact isNegatedBy_of_isTensorOf_dmodPullback _ (source_negSnd L ρ r g)
      (Prestack.isTensorOf_pair_swap hS) he
      ((vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_negatedSheaves_le _ (fun _ he =>
        automorphismLoops_image _ (local_negSnd L ρ r g) he) _ ⟨⟨M, hM⟩, rfl⟩) e he)

/-- The inverse image along the map over `h` of an invertible D-module is not twisted by both lines,
as soon as there is a pair of roots over a non-zero algebra: the sign of the second root fixes
it. -/
theorem source_notMem_heckeTwisted (P : (heckeGerbe L ρ r g).obj)
    [Nontrivial ((heckeGerbe L ρ r g).p.obj P)] {S : DModule ((squareRootGerbe L).prod T)}
    (hS : IsInvertible S) :
    inverseImage (heckeGerbeSource L ρ r g) S ∉ (heckeTwisted L ρ r g).obj (op ⦋0⦌) :=
  hS.elim fun _ h => dmodPullback_notMem_negatedSheaves _ (source_negSnd L ρ r g)
    Set.subset_union_right P h (BasePoint.isTensorOf_structureSheaf (n := 0) _ ![] fun i => i.elim0)

/-- For a trivialised line on the bundles there is an invertible D-module twisted by both lines. -/
theorem exists_isInvertible_mem_heckeTwisted {k : Type u} [Field k] [CharZero k]
    {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsSeparated X.hom] {ι : Type u} [Fintype ι]
    {L : StackLine (bunStack X G)} (t : StackLine.Iso (StackLine.trivial _) L)
    {H : ClassicalPrestack k} (ρ : StackLine H)
    (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T : ClassicalPrestack k}
    (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
    (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
      (L.pullback (heckeModified X G ι))) :
    ∃ S ∈ (heckeTwisted L ρ r g).obj (op ⦋0⦌), IsInvertible S := by
  obtain ⟨S, S', hS, h⟩ := exists_isTensorOf_mem_heckeTwisted (ρ := ρ) (r := r) g t φ
  exact ⟨S, hS, S', h⟩

end Twisted

section Trivial

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  (ι : Type u) [Fintype ι]

/-- The isomorphisms of the product of the trivial lines over `h` and over the Hecke stack with the
trivial line over `h'`. -/
abbrev TrivialProduct :=
  StackLine.Iso (((StackLine.trivial (bunStack X G)).pullback (heckeSource X G ι)).tensor
    ((StackLine.trivial (heckeStack X G ι)).pullback (BasedFunctor.id _)))
      ((StackLine.trivial (bunStack X G)).pullback (heckeModified X G ι))

/-- The gerbe of pairs of roots of trivial lines. -/
abbrev trivialGerbe : ClassicalPrestack k :=
  heckeGerbe (StackLine.trivial (bunStack X G)) (StackLine.trivial (heckeStack X G ι))
    (BasedFunctor.id _) (BasedFunctor.id (pointsStack X ι).toBasedCategory)

/-- The product of trivial lines is trivial. -/
def trivialIso : TrivialProduct X G ι where
  app a := show (HeckePoint.algebra a) ⊗[HeckePoint.algebra a] (HeckePoint.algebra a)
    ≃ₗ[HeckePoint.algebra a] (HeckePoint.algebra a) from TensorProduct.lid _ _
  naturality {a b} φ x := by
    let A := HeckePoint.algebra a
    let B := HeckePoint.algebra b
    let f : A ⊗[A] A →+ B ⊗[B] B := (((StackLine.trivial (bunStack X G)).pullback
      (heckeSource X G ι)).tensor
        ((StackLine.trivial (heckeStack X G ι)).pullback (BasedFunctor.id _))).map φ
    let p : A →+ B := ((StackLine.trivial (bunStack X G)).pullback (heckeModified X G ι)).map φ
    have key : ∀ z : A ⊗[A] A, TensorProduct.lid B B (f z) = p (TensorProduct.lid A A z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x y => exact (map_mul φ.map.hom x y).symm
      | add x y hx hy => simp only [map_add, hx, hy]
    exact key x

/-- Over every point of the Hecke stack trivial lines have a pair of roots. -/
theorem exists_heckeGerbe_point (A : (heckeStack X G ι).obj) :
    ∃ P : (heckeGerbe (StackLine.trivial (bunStack X G)) (StackLine.trivial (heckeStack X G ι))
      (BasedFunctor.id _) (BasedFunctor.id _)).obj, (fstRoot P.fst).point = A := by
  let R := (heckeStack X G ι).p.obj A
  let a : SquareRootPoint ((StackLine.trivial (bunStack X G)).pullback (heckeSource X G ι)) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  let b : SquareRootPoint ((StackLine.trivial (heckeStack X G ι)).pullback (BasedFunctor.id _)) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  exact ⟨⟨⟨a, b, CategoryTheory.Iso.refl _, IsHomLift.id rfl⟩, (heckePoints X G ι).obj A,
    CategoryTheory.Iso.refl _, IsHomLift.id rfl⟩, rfl⟩

end Trivial

section Example

open scoped MonObj in
/-- For a modification that changes the bundle the product of the roots lies over another bundle
than the first root. -/
theorem exists_source_not_iso_target :
    ∃ (k : CommRingCat.{0}) (X G : Over (Spec k)) (_ : GrpObj G) (_ : IsSeparated X.hom)
      (φ : TrivialProduct X G PUnit.{1}) (P : (trivialGerbe X G PUnit.{1}).obj),
      IsEmpty ((heckeSource X G PUnit.{1}).obj (fstRoot P.fst).point ≅
        ((heckeGerbeTarget _ _ _ _ φ).obj P).fst.point) := by
  let x : PUnit.{1} → ((algSpec (CommRingCat.of ℚ)).obj (op TwoBundles.algebra) ⟶
      TwoBundles.curve) := fun _ => CartesianMonoidalCategory.toUnit _
  obtain ⟨m⟩ := TwoBundles.exists_map_of_isEmpty
    ((TwoBundles.bundle true).pullback (graphsComplementι x))
    ((TwoBundles.bundle false).pullback (graphsComplementι x)) (𝟙 _)
    (HeckeStackSanity.isEmpty_graphsComplement x PUnit.unit)
  let A : (heckeStack TwoBundles.curve TwoBundles.group PUnit.{1}).obj :=
    ⟨TwoBundles.algebra, x, TwoBundles.bundle false, TwoBundles.bundle true, m.toIso rfl⟩
  obtain ⟨P, hP⟩ := exists_heckeGerbe_point TwoBundles.curve TwoBundles.group PUnit.{1} A
  have h : ∀ B, B = A → IsEmpty ((heckeSource _ _ _).obj B ≅ (heckeModified _ _ _).obj B) := by
    rintro _ rfl
    exact ⟨fun e => SchemeTorsor.isEmpty_rootsOfTwo.false (TwoBundles.basePoint ≫
      CartesianMonoidalCategory.lift (𝟙 TwoBundles.base) 1 ≫ (BunPoint.Hom.torsor e.inv).hom ≫
        SchemeTorsor.rootsOfTwo.pullbackFst (CartesianMonoidalCategory.toUnit TwoBundles.base))⟩
  exact ⟨_, _, _, inferInstance, inferInstance, trivialIso _ _ _, P, h _ hP⟩

/-- The spectrum of the rationals over itself. -/
abbrev ratPoint : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

/-- The trivial group over the rationals. -/
abbrev ratGroup : Over (Spec (CommRingCat.of ℚ)) := 𝟙_ (Over (Spec (CommRingCat.of ℚ)))

instance : IsSeparated ratPoint.hom :=
  inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of ℚ))))

instance : LocallyOfFinitePresentation ratGroup.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of ℚ))))

/-- The Hecke stack of the trivial group over a rational point, with no points to modify at. -/
abbrev ratHecke : ClassicalPrestack (CommRingCat.of ℚ) :=
  heckeStack ratPoint ratGroup PEmpty.{1}

/-- The trivial line on the bundles. -/
abbrev ratLine : StackLine (bunStack ratPoint ratGroup) := StackLine.trivial _

/-- The identity of the Hecke stack. -/
abbrev ratId : ratHecke.toBasedCategory ⥤ᵇ ratHecke.toBasedCategory := BasedFunctor.id _

/-- The identity of the tuples of points. -/
abbrev ratTuples : (pointsStack ratPoint PEmpty.{1}).toBasedCategory ⥤ᵇ
    (pointsStack ratPoint PEmpty.{1}).toBasedCategory := BasedFunctor.id _

/-- Over the rationals the gerbe of pairs of roots of trivial lines has a point at which the
negation of the first root is not the identity and that of the second moves the root over `r`. -/
theorem exists_heckeGerbe_neg_ne_id :
    ∃ P : (heckeGerbe ratLine (StackLine.trivial ratHecke) ratId ratTuples).obj,
      heckeGerbeNegFst _ _ _ _ P ≠ 𝟙 _ ∧
        (heckeGerbeLocal _ _ _ _).map (heckeGerbeNegSnd _ _ _ _ P) ≠ 𝟙 _ := by
  let A : ratHecke.obj := HeckeStackSanity.unmodified ratPoint ratGroup PEmpty.{1}
    (CommAlgCat.of (CommRingCat.of ℚ) (CommRingCat.of ℚ)) (fun i => i.elim)
    (SchemeTorsor.trivial ratGroup _)
  let R : CommAlgCat.{0} (CommRingCat.of ℚ) := ratHecke.p.obj A
  let a : SquareRootPoint ((StackLine.trivial (bunStack ratPoint ratGroup)).pullback
      (heckeSource ratPoint ratGroup PEmpty.{1})) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  let b : SquareRootPoint ((StackLine.trivial ratHecke).pullback
      (BasedFunctor.id ratHecke.toBasedCategory)) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  have neg : -(1 : R) ≠ 1 := by
    change -(1 : ℚ) ≠ 1
    norm_num
  refine ⟨⟨⟨a, b, CategoryTheory.Iso.refl _, IsHomLift.id rfl⟩,
    (heckePoints ratPoint ratGroup PEmpty.{1}).obj A, CategoryTheory.Iso.refl _,
    IsHomLift.id rfl⟩, fun h => neg ?_, fun h => neg ?_⟩
  · exact congrArg (fun f => (homFst f.fst).root (1 : R)) h
  · exact congrArg (fun f => f.root (1 : R)) h

/-- Over the rationals a D-module half-twisted by the trivial line need not be twisted by both lines
along `h`. -/
theorem exists_source_not_mem_heckeTwisted :
    ∃ S ∈ (halfTwistedProd ratLine (pointsStack ratPoint PEmpty.{1})).obj (op ⦋0⦌),
      inverseImage (heckeGerbeSource ratLine (StackLine.trivial ratHecke) ratId ratTuples) S ∉
        (heckeTwisted _ _ _ _).obj (op ⦋0⦌) := by
  obtain ⟨S, hS, h⟩ := exists_isInvertible_mem_halfTwistedProd (pointsStack ratPoint PEmpty.{1})
    (StackLine.Iso.refl ratLine)
  obtain ⟨P, hP⟩ := exists_heckeGerbe_point ratPoint ratGroup PEmpty.{1}
    (HeckeStackSanity.unmodified ratPoint ratGroup PEmpty.{1}
      (CommAlgCat.of (CommRingCat.of ℚ) (CommRingCat.of ℚ)) (fun i => i.elim)
      (SchemeTorsor.trivial ratGroup _))
  have hR : Nontrivial (ratHecke.p.obj (fstRoot P.fst).point) := by
    rw [hP]
    exact inferInstanceAs (Nontrivial ℚ)
  exact ⟨S, hS, haveI : Nontrivial ((heckeGerbe _ _ _ _).p.obj P) := hR
    source_notMem_heckeTwisted _ _ _ _ P h⟩

end Example

end LanglandsStatement.HeckeTwistSanity

end
