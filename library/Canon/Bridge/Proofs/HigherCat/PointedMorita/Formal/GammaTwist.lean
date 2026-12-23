import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Companion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoTwist
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Twist

/-!
# The calculus of a Segal diagram has twists

The comparisons of totals carry the middle restriction of an arrow of triangles whose middle is a
path to a path arrow, so two such arrows with the same edges differ by an invertible endomorphism
of the target.

## Main results

* `HigherCat.GammaFibred.Fam.map_mapTotal_resIso`
* `HigherCat.GammaFibred.hasTwists_weakCalculus`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

namespace Fam

variable {K : Type} [Category.{0} K] {P P' : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) (hP' : HasSegalEquivalences P') (η : P ⟶ P') {n m : K}

/-- The comparisons of totals commute with those of restrictions. -/
theorem map_mapTotal_resIso (θ : n ⟶ m) (X : Fam P n)
    (h : (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.obj
        ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.total hP)) =
      (P'.map (hom₂ (𝟙 _) θ)).toFunctor.obj
        ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (X.total hP))) :
    (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.map (resIso hP θ X) ≫
        mapTotal hP hP' η (X.res θ) =
      eqToHom h ≫ (P'.map (hom₂ (𝟙 _) θ)).toFunctor.map (mapTotal hP hP' η X) ≫
        resIso hP' θ (X.mapFam η) ≫ eqToHom (congrArg (total hP') (mapFam_res η θ X)) := by
  have hv : ∀ {c : SegalGamma × K} {a b : P'.obj c} (h : a = b),
      vert (eqToHom h) = eqToHom (congrArg (Grothendieck.mk c) h) := by
    intro c a b h
    subst h
    simp [vert_id]
  have hT : ∀ {A B : Fam P' m} (h : A = B),
      vert (eqToHom (congrArg (total hP') h)) = onTotal hP' (isFull_eqToHom hP' h) := by
    intro A B h
    subst h
    simp only [eqToHom_refl]
    rw [vert_id]
    exact (onTotal_id hP' A).symm
  refine vert_injective (hom_ext_of_isCocart
    ((isCocart_push (hom₂ (𝟙 _) θ) (X.total hP)).map η) ?_ ?_)
  · rw [vert_base, vert_base]
  · have hβ : IsFull hP' (resArr hP' θ (X.mapFam η) ≫
        eqToHom (congrArg (lift hP') (mapFam_res η θ X))) θ :=
      ⟨((isFull_resArr hP' θ _).comp hP' (isFull_eqToHom hP' (mapFam_res η θ X))).1,
        ((isFull_resArr hP' θ _).comp hP' (isFull_eqToHom hP' (mapFam_res η θ X))).2.trans
          (Category.comp_id θ)⟩
    have e₁ := map_onTotal hP hP' η (isFull_resArr hP θ X) hβ (map_resArr hP hP' η θ X)
    rw [vert_comp, vert_comp, vert_comp, vert_comp, ← imageHom_vert, ← imageHom_comp_assoc (η := η),
      push_resIso, e₁, hv, hT (mapFam_res η θ X),
      imageHom_push η _ _ (congrArg (Grothendieck.mk _) h.symm),
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% vert_push (hom₂ (𝟙 _) θ) (mapTotal hP hP' η X), push_resIso_assoc, onTotal_comp]
    exact congrArg _ (onTotal_congr hP' _ _ rfl)

/-- The comparisons of totals are invertible. -/
theorem isIso_mapTotal (X : Fam P n) : IsIso (mapTotal hP hP' η X) := inferInstance

/-- After the comparisons of totals, the image of an arrow whose restriction is the image of an
arrow is the image of the conjugate of that arrow. -/
theorem map_comparison (θ : n ⟶ m) {X Y : Fam P n}
    (w : (X.mapFam η).total hP' ⟶ (Y.mapFam η).total hP')
    (f : (X.res θ).total hP ⟶ (Y.res θ).total hP)
    (e : Mor.map hP' η ⟨_, _, f⟩ = (⟨_, _, resHom hP' θ w⟩ : Mor hP' m))
    (hX : (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.obj
        ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.total hP)) =
      (P'.map (hom₂ (𝟙 _) θ)).toFunctor.obj
        ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (X.total hP)))
    (hY : (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.obj
        ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (Y.total hP)) =
      (P'.map (hom₂ (𝟙 _) θ)).toFunctor.obj
        ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (Y.total hP))) :
    (P'.map (hom₂ (𝟙 _) θ)).toFunctor.map
        (mapTotal hP hP' η X ≫ w ≫ inv (mapTotal hP hP' η Y)) =
      eqToHom hX.symm ≫ (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.map (conj hP θ f) ≫
        eqToHom hY := by
  have eX := map_mapTotal_resIso hP hP' η θ X hX
  have eY := map_mapTotal_resIso hP hP' η θ Y hY
  have key : ∀ {U U' V V' : Fam P' m} (hU : U = U') (hV : V = V')
      (g : U.total hP' ⟶ V.total hP') (g' : U'.total hP' ⟶ V'.total hP'),
      (⟨U', V', g'⟩ : Mor hP' m) = ⟨U, V, g⟩ →
      g = eqToHom (congrArg (total hP') hU) ≫ g' ≫ eqToHom (congrArg (total hP') hV.symm) := by
    intro U U' V V' hU hV g g' e
    subst hU hV
    obtain rfl : g' = g := eq_of_heq (Mor.mk.inj e).2.2
    simp
  have hw : (P'.map (hom₂ (𝟙 _) θ)).toFunctor.map w ≫ resIso hP' θ (Y.mapFam η) =
      resIso hP' θ (X.mapFam η) ≫ eqToHom (congrArg (total hP') (mapFam_res η θ X)) ≫
        mapHom hP hP' η f ≫ eqToHom (congrArg (total hP') (mapFam_res η θ Y).symm) :=
    (resIso_resHom hP' θ w).symm.trans
      (congrArg (_ ≫ ·) (key (mapFam_res η θ X) (mapFam_res η θ Y) _ _ e))
  rw [← cancel_mono ((P'.map (hom₂ (𝟙 _) θ)).toFunctor.map (mapTotal hP hP' η Y) ≫
    resIso hP' θ (Y.mapFam η) ≫ eqToHom (congrArg (total hP') (mapFam_res η θ Y)))]
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.inv_hom_id_assoc, conj]
  rw [reassoc_of% hw, ← eY, IsIso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← mapTotal_mapHom, reassoc_of% eX]
  simp

/-- Arrows with equal restrictions have equal images after conjugation. -/
theorem map_eq_of_resHom_eq (θ : n ⟶ m) {X Y : Fam P n}
    {a b : P.obj (((1 : ℕ) : SegalGamma), n)} (s : a ⟶ X.total hP) (t : Y.total hP ⟶ b)
    {w w' : X.total hP ⟶ Y.total hP}
    (e : (⟨_, _, resHom hP θ w⟩ : Mor hP m) = ⟨_, _, resHom hP θ w'⟩) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.map (s ≫ w ≫ t) =
      (P.map (hom₂ (𝟙 _) θ)).toFunctor.map (s ≫ w' ≫ t) := by
  have e' : resHom hP θ w = resHom hP θ w' := eq_of_heq (Mor.mk.inj e).2.2
  rw [resHom_eq, resHom_eq, cancel_epi, cancel_mono] at e'
  simp [e']

end Fam

open PointedMorita

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- The image of an arrow of the ground diagram is a path arrow. -/
theorem isPath_map_groundMap {m : SegalGamma} {a : SimplexCategoryᵒᵖ}
    {p q : HoPoint ((isSegalDiagram_ground hA).row m a)} (f : p ⟶ q) :
    HoPoint.IsPath ((HoPoint.map (hZ' := hA.row m a) (((groundMap A).app m).app a)).map f) :=
  (isPath_hoFunctor_ground hA f).map _

/-- Two arrows of totals of triangles with the same edges, the middle of the first the image of
an arrow of the ground chains, differ by an invertible endomorphism. -/
theorem exists_twist_total (X Y : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋2⦌))
    (w w' : (X.mapFam (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A))).total
        (hasSegalEquivalences_hoFunctor hA) ⟶
      (Y.mapFam (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A))).total
        (hasSegalEquivalences_hoFunctor hA))
    (h₀ : Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 1) (n := 2) ![0, 1]).op w =
      Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 1) (n := 2) ![0, 1]).op w')
    (h₁ : Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 1) (n := 2) ![1, 2]).op w =
      Fam.resHom (hasSegalEquivalences_hoFunctor hA) (vtx (m := 1) (n := 2) ![1, 2]).op w')
    (f : (X.res (vtx (m := 0) (n := 2) ![1]).op).total
        (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) ⟶
      (Y.res (vtx (m := 0) (n := 2) ![1]).op).total
        (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)))
    (e₀ : Mor.map (hasSegalEquivalences_hoFunctor hA)
        (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) ⟨_, _, f⟩ =
      (⟨_, _, Fam.resHom (hasSegalEquivalences_hoFunctor hA)
        (vtx (m := 0) (n := 2) ![1]).op w⟩ : Mor (hasSegalEquivalences_hoFunctor hA) _)) :
    ∃ u, IsIso u ∧ w ≫ u = w' := by
  let η := hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)
  let hP₀ := hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)
  let hP := hasSegalEquivalences_hoFunctor hA
  let θ : op ⦋2⦌ ⟶ op ⦋0⦌ := (vtx (m := 0) (n := 2) ![1]).op
  let s := Fam.mapTotal hP₀ hP η X
  let t := Fam.mapTotal hP₀ hP η Y
  have : IsIso s := Fam.isIso_mapTotal hP₀ hP η X
  have : IsIso t := Fam.isIso_mapTotal hP₀ hP η Y
  let v := s ≫ w ≫ inv t
  let v' := s ≫ w' ≫ inv t
  have nat : ∀ Z : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋2⦌),
      (η.app (((1 : ℕ) : SegalGamma), op ⦋0⦌)).toFunctor.obj
        (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) θ)).toFunctor.obj (Z.total hP₀)) =
      ((hoFunctor hA).map (hom₂ (𝟙 _) θ)).toFunctor.obj
        ((η.app (((1 : ℕ) : SegalGamma), op ⦋2⦌)).toFunctor.obj (Z.total hP₀)) := fun Z =>
    congrArg (fun T : (hoFunctor (isSegalDiagram_ground hA)).obj
        (((1 : ℕ) : SegalGamma), op ⦋2⦌) ⟶
      (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋0⦌) => T.toFunctor.obj (Z.total hP₀))
      (η.naturality (hom₂ (𝟙 _) θ))
  -- after the comparisons the middle restriction is a path arrow
  have hC : HoPoint.IsPath (hZ := hA.row _ (op ⦋0⦌))
      (((hoFunctor hA).map (hom₂ (𝟙 _) θ)).toFunctor.map (s ≫ w ≫ inv t)) := by
    rw [Fam.map_comparison hP₀ hP η θ w f e₀ (nat X) (nat Y)]
    exact (HoPoint.isPath_eqToHom _).comp ((isPath_map_groundMap hA _).comp
      (HoPoint.isPath_eqToHom _))
  have hmid : resMap A (vtx (m := 1) (n := 2) ![0, 1]).op ≫
      resMap A (vtx (m := 0) (n := 1) ![1]).op = resMap A θ := by
    rw [resMap_eq, resMap_eq, resMap_eq, ← Functor.map_comp]
    exact congrArg (fun r : ⦋0⦌ ⟶ ⦋2⦌ => (A.obj _).map r.op)
      (show vtx (m := 0) (n := 1) ![1] ≫ vtx (m := 1) (n := 2) ![0, 1] = vtx ![1] by decide)
  obtain ⟨u, hu, e⟩ := HoPoint.exists_comp_eq_of_cover (hA.row _ (op ⦋2⦌)) (hA.row _ (op ⦋1⦌))
    (hA.row _ (op ⦋1⦌)) (hA.row _ (op ⦋0⦌)) (isHomotopyPullback_resMap hA isCover_two)
    v v'
    (Fam.map_eq_of_resHom_eq hP _ _ _ (congrArg (Mor.mk _ _) h₀))
    (Fam.map_eq_of_resHom_eq hP _ _ _ (congrArg (Mor.mk _ _) h₁)) (by
      have key : ∀ (χ : (A.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋2⦌) ⟶
          (A.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)), χ = resMap A θ →
          HoPoint.IsPath ((HoPoint.map (hZ := hA.row _ (op ⦋2⦌)) (hZ' := hA.row _ (op ⦋0⦌)) χ).map
            v) := by
        rintro χ rfl
        exact hC
      have k := key _ hmid
      rw [HoPoint.map_comp (hZ' := hA.row _ (op ⦋1⦌))] at k
      exact k)
  let u' : (η.app (((1 : ℕ) : SegalGamma), op ⦋2⦌)).toFunctor.obj (Y.total hP₀) ⟶
      (η.app (((1 : ℕ) : SegalGamma), op ⦋2⦌)).toFunctor.obj (Y.total hP₀) := u
  have hu' : IsIso u' := hu
  have e' : (s ≫ w ≫ inv t) ≫ u' = s ≫ w' ≫ inv t := e
  refine ⟨inv t ≫ u' ≫ t, IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hu' ‹IsIso t›), ?_⟩
  rw [← cancel_mono (inv t), ← cancel_epi s]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at e' ⊢
  exact e'

/-- The chains of a Segal diagram have twists. -/
theorem hasTwists_weakCalculus : (weakCalculus hA).HasTwists := by
  intro (w : Mor (hasSegalEquivalences_hoFunctor hA) (op ⦋2⦌))
    (w' : Mor (hasSegalEquivalences_hoFunctor hA) (op ⦋2⦌)) hs ht h₀ h₁ hm
  obtain ⟨X, Y, w⟩ := w
  obtain ⟨X', Y', w'⟩ := w'
  obtain rfl : X = X' := hs
  obtain rfl : Y = Y' := ht
  obtain ⟨X₀, rfl⟩ := groundChainsMap_ob_surjective hA 2 X
  obtain ⟨Y₀, rfl⟩ := groundChainsMap_ob_surjective hA 2 Y
  obtain ⟨⟨P₀, Q₀, f₀⟩, e₀⟩ := hm
  let η := hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)
  obtain rfl : P₀ = X₀.res (vtx (m := 0) (n := 2) ![1]).op := groundChainsMap_ob_injective hA 0
    ((congrArg Mor.src e₀).trans (Fam.mapFam_res η _ X₀))
  obtain rfl : Q₀ = Y₀.res (vtx (m := 0) (n := 2) ![1]).op := groundChainsMap_ob_injective hA 0
    ((congrArg Mor.tgt e₀).trans (Fam.mapFam_res η _ Y₀))
  obtain ⟨u, hu, e⟩ := exists_twist_total hA X₀ Y₀ w w' (eq_of_heq (Mor.mk.inj h₀).2.2)
    (eq_of_heq (Mor.mk.inj h₁).2.2) f₀ e₀
  exact ⟨⟨_, _, u⟩, rfl, (isIso_squareData_iff _ _).2 hu,
    (Mor.comp_mk _ _ rfl).trans (congrArg (Mor.mk _ _) e)⟩

end HigherCat.GammaFibred
