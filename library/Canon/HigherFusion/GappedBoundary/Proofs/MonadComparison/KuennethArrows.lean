/-
The tensor product of arrows between endomorphisms of a unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Kuenneth
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorSpan

/-!
# The tensor product of endomorphisms of a unit, on 2-morphisms

Over the pair of a unit with itself the tensor product composes the endomorphisms of the unit, and
whiskering by an invertible arrow out of the identity is an equivalence. So, for a pair over two
endomorphisms, tensoring with a split summand inclusion out of the identity is fully faithful.

* `HigherFusion.CompSpan.arrows`: the composition of arrows between two pairs.
* `HigherFusion.unitPair`, `HigherFusion.exists_isEquivalence_unitArrows`: units.
* `HigherFusion.IsSplitInclusion.comp_left`: split inclusions after invertible arrows.
* `HigherFusion.full_faithful_tensor_splitInclusion`: **Künneth, one variable held.**
* `HigherFusion.existsUnique_retract_corner`: the corner of a retract.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 1 + 2)} {a a' : A.Obj} {b b' : B.Obj}
  {d d' : D.Obj}

/-- The composition of arrows between two pairs. -/
@[simps apex first second third]
def arrows (s : CompSpan A B D) (τ : s.Point a b d) (τ' : s.Point a' b' d') :
    CompSpan (n := n) (A.homSpace a a') (B.homSpace b b') (D.homSpace d d') :=
  ⟨s.apex.homSpace τ.pt τ'.pt, homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq,
    homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq, homSpaceMapOfEq s.third τ.third_eq τ'.third_eq,
    isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq⟩

/-- The identities of the members of a pair. -/
def idPoint (s : CompSpan A B D) (τ : s.Point a b d) :
    (s.arrows τ τ).Point (A.idHom a) (B.idHom b) (D.idHom d) where
  pt := s.apex.idHom τ.pt
  fst_eq := objMap_homSpaceMapOfEq_idHom s.first τ.fst_eq
  snd_eq := objMap_homSpaceMapOfEq_idHom s.second τ.snd_eq
  third_eq := objMap_homSpaceMapOfEq_idHom s.third τ.third_eq

/-- With a section of the first and third legs whose second leg goes through a contractible space,
some invertible arrow composes in the second variable to an equivalence. -/
theorem exists_isEquivalence_sectL {m : ℕ} {U V L : NUpleSimplicialSpace.{v} (m + 2)}
    (S : CompSpan U V U) (w : U ⟶ S.apex) (l : U ⟶ L) (r : L ⟶ V) (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) (hβ : w ≫ S.second = l ≫ r)
    (hα : w ≫ S.first = 𝟙 U) (hγ : w ≫ S.third = 𝟙 U) {o : U.Obj} {o' : V.Obj}
    (τo : S.Point o o' o) (ho : τo.pt = objMap w o) (t : U.Obj) :
    ∃ (b : V.Obj) (τ : S.Point t b t) (k : hoCat (V.homSpace o' b)),
      IsIso (hoCat.homMk k.as) ∧ (Prod.sectL _ k ⋙ S.comp τo τ).IsEquivalence := by
  let τ : S.Point t (objMap (l ≫ r) t) t := ⟨objMap w t, congrArg (fun φ => objMap φ t) hα,
    congrArg (fun φ => objMap φ t) hβ, congrArg (fun φ => objMap φ t) hγ⟩
  obtain ⟨k, hk, ⟨i⟩⟩ := exists_arrowComp_unit S.swap.isPairSpan w l r hL hw hβ hα hγ τo.swap
    τ.swap ho rfl
  obtain ⟨j⟩ := S.nonempty_comp_swap τo τ
  exact ⟨_, τ, hoCat.mk k, hk, Functor.isEquivalence_of_iso (i.symm ≪≫
    Functor.isoWhiskerLeft _ j ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩

/-- With a section of all three legs, the second through a contractible space, whiskering between
arrows at an object by some invertible arrow out of its identity is an equivalence. -/
theorem exists_isEquivalence_arrows_sectL {L : NUpleSimplicialSpace.{v} (n + 1 + 2)}
    (s : CompSpan A A A) (f : A ⟶ s.apex) (l : A ⟶ L) (r : L ⟶ A) (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) (e₁ : f ≫ s.first = 𝟙 A)
    (e₂ : f ≫ s.second = l ≫ r) (e₃ : f ≫ s.third = 𝟙 A) {u : A.Obj} (π : s.Point u u u)
    (hπ : π.pt = objMap f u) (t : (A.homSpace u u).Obj) :
    ∃ (b : (A.homSpace u u).Obj) (τ : (s.arrows π π).Point t b t)
      (k : hoCat ((A.homSpace u u).homSpace (A.idHom u) b)),
      IsIso (hoCat.homMk k.as) ∧
        (Prod.sectL _ k ⋙ (s.arrows π π).comp (s.idPoint π) τ).IsEquivalence := by
  obtain ⟨p, h₁, h₂, h₃⟩ := π
  subst hπ
  let a := objMap l u
  have hr : objMap r a = u := (congrArg (fun φ => objMap φ u) e₂).symm.trans h₂
  let w := homSpaceMapOfEq f (rfl : objMap f u = _) (rfl : objMap f u = _)
  have hid : ∀ (g : s.apex ⟶ A) (h : objMap g (objMap f u) = u), f ≫ g = 𝟙 A →
      w ≫ homSpaceMapOfEq g h h = 𝟙 _ := fun g h e =>
    (homSpaceMapOfEq_comp f g rfl rfl h h (h : objMap (f ≫ g) u = u) h).symm.trans
      ((homSpaceMapOfEq_congr e (h : objMap (f ≫ g) u = u) h (rfl : objMap (𝟙 A) u = u) rfl).trans
        (homSpaceMapOfEq_id _ _ _ _))
  let P : NUpleSimplicialSpace.{v} (n + 1 + 2) :=
    (Functor.const (Fin (n + 1 + 2) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{v})
  have hw' : ∀ K, IsWeakEquivalence ((toPoint (L.homSpace a a)).app K) := fun K => by
    obtain ⟨hT⟩ := nonempty_isTerminal_homSpace_obj P
      (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) (objMap (toPoint L) a) (objMap (toPoint L) a) K
    exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
      ((isWeakEquivalence_homSpaceMapOfEq_app (toPoint L) (x := a) (x' := a) rfl rfl
        hL.kanComplex_level (fun _ => kanComplex_stdSimplex_zero) hw K).comp
      (isWeakEquivalence_of_isIso (hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom))
  exact exists_isEquivalence_sectL (s.arrows ⟨_, h₁, h₂, h₃⟩ ⟨_, h₁, h₂, h₃⟩) w
    (homSpaceMapOfEq l (rfl : _ = a) (rfl : _ = a)) (homSpaceMapOfEq r hr hr) (hL.homSpace a a) hw'
    (homSpaceMapOfEq_square e₂ rfl rfl rfl rfl h₂ h₂ hr hr) (hid _ h₁ e₁) (hid _ h₃ e₃) _
    (objMap_homSpaceMapOfEq_idHom f rfl).symm t

end CompSpan

section Split

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} {hY : IsCompleteNFoldSegal Y}
  {a b c : Y.Obj}

/-- A split inclusion after an invertible arrow is one. -/
theorem IsSplitInclusion.comp_left {k : hoCat (Y.homSpace b c)} (hk : IsSplitInclusion hY k)
    (e : hoCat (Y.homSpace a b)) [IsIso (hoCat.homMk e.as)] :
    IsSplitInclusion hY ((compFunctor hY a b c).obj (e, k)) := by
  obtain ⟨l, ε, ⟨η⟩, hε⟩ := hk
  obtain ⟨e', he'⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice (inv (hoCat.homMk e.as))
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY
    (a := ((compFunctor hY a b a).obj (e, hoCat.mk e')).as) (a' := Y.idHom a)
    ((homMk_compFunctor_obj hY e (hoCat.mk e')).trans ((congrArg (hoCat.homMk e.as ≫ ·) he').trans
      ((IsIso.hom_inv_id _).trans (hoCat.homMk_idHom a).symm)))
  obtain ⟨i'⟩ := nonempty_iso_of_homMk_eq hY
    (a := ((compFunctor hY b a b).obj (hoCat.mk e', e)).as) (a' := Y.idHom b)
    ((homMk_compFunctor_obj hY (hoCat.mk e') e).trans ((congrArg (· ≫ hoCat.homMk e.as) he').trans
      ((IsIso.inv_hom_id _).trans (hoCat.homMk_idHom b).symm)))
  obtain ⟨A₁⟩ := nonempty_compRight_comp hY (a := a) l (hoCat.mk e')
  obtain ⟨A₂⟩ := nonempty_compRight_comp hY (a := a) k l
  obtain ⟨ρ⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := b)
  obtain ⟨ρ'⟩ := nonempty_compFunctor_rightUnit hY (a := c) (b := b)
  obtain ⟨A₃⟩ := nonempty_compRight_comp hY (a := c) e k
  obtain ⟨A₄⟩ := nonempty_compRight_comp hY (a := c) (hoCat.mk e') e
  obtain ⟨L⟩ := nonempty_compLeft_comp hY (d := c) e k
  let l' := (compFunctor hY c b a).obj (l, hoCat.mk e')
  let y := (compFunctor hY a b c).obj (e, k)
  let F : (compFunctor hY c a c).obj (l', y) ≅ (compFunctor hY c b c).obj (l, k) :=
    (A₃.app l').symm ≪≫ (compRight hY c k).mapIso (A₄.app l ≪≫
      (compFunctor hY c b b).mapIso ((Iso.refl l).prod i') ≪≫ ρ'.app l)
  refine ⟨l', F.hom ≫ ε, ⟨(A₁.app y).symm ≪≫ (compRight hY a (hoCat.mk e')).mapIso (A₂.app e ≪≫
    (compFunctor hY a b b).mapIso ((Iso.refl e).prod η) ≪≫ ρ.app e) ≪≫ i⟩, ?_⟩
  have h := (NatIso.isIso_map_iff L ε).1 (isIso_map_of_isIso (compLeft hY c e) hε)
  have hF : IsIso ((compLeft hY c y).map F.hom) := isIso_map_of_isIso _ (Iso.isIso_hom F)
  change IsIso ((compLeft hY c y).map (F.hom ≫ ε))
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' hF h

end Split

/-- If near a first member some invertible arrow composes to an equivalence, split inclusions
compose to fully faithful functors. -/
theorem CompSpan.full_faithful_comp_splitInclusion {n : ℕ}
    {U V : NUpleSimplicialSpace.{v} (n + 2)} (S : CompSpan U V U) {o t : U.Obj} {o' t' : V.Obj}
    {d : U.Obj} (τo : S.Point o o' o) (T : S.Point t t' d)
    (hu : ∃ (b : V.Obj) (τ : S.Point t b t) (k : hoCat (V.homSpace o' b)),
      IsIso (hoCat.homMk k.as) ∧ (Prod.sectL _ k ⋙ S.comp τo τ).IsEquivalence)
    {hV : IsCompleteNFoldSegal V} {y : hoCat (V.homSpace o' t')} (hy : IsSplitInclusion hV y) :
    (Prod.sectL _ y ⋙ S.comp τo T).Full ∧ (Prod.sectL _ y ⋙ S.comp τo T).Faithful := by
  obtain ⟨b, τ, k, hk, hE⟩ := hu
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hV.1.isSegalSpace_zeroSlice (inv (hoCat.homMk k.as))
  have : IsIso (hoCat.homMk (hoCat.mk k').as) := (congrArg IsIso hk').mpr inferInstance
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hV
    (a := ((compFunctor hV o' b o').obj (k, hoCat.mk k')).as) (a' := V.idHom o')
    ((homMk_compFunctor_obj hV k (hoCat.mk k')).trans ((congrArg (hoCat.homMk k.as ≫ ·) hk').trans
      ((IsIso.hom_inv_id _).trans (hoCat.homMk_idHom _).symm)))
  obtain ⟨A⟩ := nonempty_compLeft_comp hV (d := t') k (hoCat.mk k')
  obtain ⟨ρ⟩ := nonempty_compFunctor_leftUnit hV (a := o') (b := t')
  have hU : IsCompleteNFoldSegal U := S.isPairSpan.fst_complete
  exact S.full_faithful_comp_summand hU τo τ T k ⟨inferInstance, inferInstance⟩
    (A.app y ≪≫ (compFunctor hV _ _ t').mapIso (i.prod (Iso.refl y)) ≪≫ ρ.app y)
    (hy.comp_left (hoCat.mk k'))

section Corner

variable {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] (Φ : 𝒞 × 𝒟 ⥤ ℰ) {y y₀ : 𝒟}

/-- **The corner of a retract.** If composing with a retract is fully faithful, the arrows between
images in the corner of its idempotent are the images of one and only one arrow. -/
theorem existsUnique_retract_corner [(Prod.sectL 𝒞 y₀ ⋙ Φ).Full]
    [(Prod.sectL 𝒞 y₀ ⋙ Φ).Faithful] (i : y₀ ⟶ y) (r : y ⟶ y₀) (hir : i ≫ r = 𝟙 y₀) {x x' : 𝒞}
    (f : Φ.obj (x, y) ⟶ Φ.obj (x', y))
    (hl : Φ.map (Prod.mkHom (𝟙 x) (r ≫ i)) ≫ f = f)
    (hr : f ≫ Φ.map (Prod.mkHom (𝟙 x') (r ≫ i)) = f) :
    ∃! g : x ⟶ x', Φ.map (Prod.mkHom g (r ≫ i)) = f := by
  let a : Φ.obj (x, y₀) ⟶ Φ.obj (x, y) := Φ.map (Prod.mkHom (𝟙 x) i)
  let b : Φ.obj (x', y) ⟶ Φ.obj (x', y₀) := Φ.map (Prod.mkHom (𝟙 x') r)
  obtain ⟨g, hg⟩ : ∃ g : x ⟶ x', Φ.map (Prod.mkHom g (𝟙 y₀)) = a ≫ f ≫ b :=
    (Prod.sectL 𝒞 y₀ ⋙ Φ).map_surjective (a ≫ f ≫ b)
  refine ⟨g, ?_, fun g' hg' => (Prod.sectL 𝒞 y₀ ⋙ Φ).map_injective ?_⟩
  · have e : Prod.mkHom g (r ≫ i) =
        Prod.mkHom (𝟙 x) r ≫ Prod.mkHom g (𝟙 y₀) ≫ Prod.mkHom (𝟙 x') i := by
      simp
    change Φ.map (Prod.mkHom g (r ≫ i)) = f
    rw [e, Φ.map_comp, Φ.map_comp, hg, Category.assoc, Category.assoc, ← Φ.map_comp,
      mkHom_comp, Category.comp_id, hr, ← Φ.map_comp_assoc, mkHom_comp, Category.comp_id, hl]
  · change Φ.map (Prod.mkHom g' (𝟙 y₀)) = Φ.map (Prod.mkHom g (𝟙 y₀))
    refine Eq.trans ?_ hg.symm
    change Φ.map (Prod.mkHom g' (r ≫ i)) = f at hg'
    rw [← hg', ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (by simp [hir])

end Corner

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  (z : (C.obj (0 : ℕ)).Obj)

variable (C) in
/-- The image of an object over `⟨0⟩`. -/
abbrev unitImage : (C.obj (1 : ℕ)).Obj := objMap (C.map gammaFromZero) z

variable (C) in
/-- The image of an object over `⟨0⟩` is the unit under itself. -/
theorem unitUnder_unitImage : unitUnder (unitImage C z) = unitImage C z :=
  (congrArg (fun φ => objMap φ z) (C.map_comp gammaFromZero (gammaToZero 1 ≫ gammaFromZero))).symm
    |>.trans (congrArg (fun φ => objMap (C.map φ) z) (SegalGamma.hom_ext (by decide)))

/-- The pair of the image of an object over `⟨0⟩` with itself. -/
def unitPair : (tensorSpan hC).Point (unitImage C z) (unitImage C z) (unitImage C z) where
  pt := (tensorRightUnit hC (unitImage C z)).pt
  fst_eq := (tensorRightUnit hC (unitImage C z)).fst_eq
  snd_eq := (tensorRightUnit hC (unitImage C z)).snd_eq.trans (unitUnder_unitImage C z)
  third_eq := (tensorRightUnit hC (unitImage C z)).third_eq

/-- **Units.** Near any endomorphism of the unit some invertible arrow out of the identity
composes, in the second variable, to an equivalence. -/
theorem exists_isEquivalence_unitArrows
    (t : ((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z)).Obj) :
    ∃ (b : ((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z)).Obj)
      (τ : ((tensorSpan hC).arrows (unitPair hC z) (unitPair hC z)).Point t b t)
      (k : hoCat (((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z)).homSpace
        ((C.obj (1 : ℕ)).idHom (unitImage C z)) b)),
      IsIso (hoCat.homMk k.as) ∧ (Prod.sectL _ k ⋙ ((tensorSpan hC).arrows (unitPair hC z)
        (unitPair hC z)).comp ((tensorSpan hC).idPoint (unitPair hC z)) τ).IsEquivalence := by
  refine CompSpan.exists_isEquivalence_arrows_sectL (n := 0) (tensorSpan hC)
    (C.map (SegalGamma.ofFun ![1])) (C.map (gammaToZero 1)) (C.map gammaFromZero)
    (hC.2 (0 : ℕ)).1 (fun K => ?_) ?_ (gammaMap_eq C (by decide)) ?_ (unitPair hC z) rfl t
  · have h := (hC.1.isWeakEquivalence_toUnit_obj_zero K).comp
      (isWeakEquivalence_of_isIso ((Limits.IsTerminal.uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit SSet.stdSimplex.isTerminalObj₀).hom))
    exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp h
  · exact (C.map_comp (SegalGamma.ofFun ![1]) (SegalGamma.segalMorphism 2 0)).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _))
  · exact (C.map_comp (SegalGamma.ofFun ![1]) gammaFold).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _))

/-- **Künneth, one variable held.** Over the pair of the unit with itself, tensoring with a split
inclusion out of the identity is fully faithful. -/
theorem full_faithful_tensor_splitInclusion
    {hU : IsCompleteNFoldSegal (n := 2) ((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z))}
    {t t' d : ((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z)).Obj}
    (T : ((tensorSpan hC).arrows (unitPair hC z) (unitPair hC z)).Point t t' d)
    {y : hoCat (((C.obj (1 : ℕ)).homSpace (unitImage C z) (unitImage C z)).homSpace
      ((C.obj (1 : ℕ)).idHom (unitImage C z)) t')}
    (hy : IsSplitInclusion (n := 0) hU y) :
    (Prod.sectL _ y ⋙ ((tensorSpan hC).arrows (unitPair hC z) (unitPair hC z)).comp
        ((tensorSpan hC).idPoint (unitPair hC z)) T).Full ∧
      (Prod.sectL _ y ⋙ ((tensorSpan hC).arrows (unitPair hC z) (unitPair hC z)).comp
        ((tensorSpan hC).idPoint (unitPair hC z)) T).Faithful := by
  exact CompSpan.full_faithful_comp_splitInclusion _ _ T (exists_isEquivalence_unitArrows hC z t) hy

end HigherFusion

end
