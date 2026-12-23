/-
Operations in two discs commute on the points and coupons at families of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsRelabel

/-!
# Interchange laws

Operations on the points at families of planes whose components are the isomorphisms in copies of
the plane, placed inside the planes, commute when they act in two discs: in the copies of the
plane of the last family each of the two orders is the same isomorphism in each copy.

## Main statements

* `RibbonGraphB.fuseAt_fuseAt`, `unitAt_unitAt`, `fuseAt_unitAt`: the three laws of interchange.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

section Arrows

variable {D E : Type*} [Category D] [Category E] {J : Type*}

/-- An isomorphism after an equality of objects is the same arrow. -/
theorem arrow_mk_trans_left {A B Z : D} {i : A ≅ B} (hi : ∃ h, i.hom = eqToHom h) (x : B ≅ Z) :
    Arrow.mk (i ≪≫ x).hom = Arrow.mk x.hom := by
  obtain ⟨_, hi⟩ := hi
  rw [Iso.trans_hom, hi]
  exact arrow_mk_eqToHom_left _ _

/-- An isomorphism before an equality of objects is the same arrow. -/
theorem arrow_mk_trans_right {A B Z : D} (x : A ≅ B) {i : B ≅ Z} (hi : ∃ h, i.hom = eqToHom h) :
    Arrow.mk (x ≪≫ i).hom = Arrow.mk x.hom := by
  obtain ⟨h, hi⟩ := hi
  subst h
  rw [Iso.trans_hom, hi, eqToHom_refl, Category.comp_id]

/-- Equalities of objects compose. -/
theorem exists_trans_hom_eq_eqToHom {A B Z : D} {i : A ≅ B} (hi : ∃ h, i.hom = eqToHom h)
    {j : B ≅ Z} (hj : ∃ h, j.hom = eqToHom h) : ∃ h, (i ≪≫ j).hom = eqToHom h := by
  obtain ⟨h, hi⟩ := hi
  obtain ⟨h', hj⟩ := hj
  exact ⟨h.trans h', by rw [Iso.trans_hom, hi, hj, eqToHom_trans]⟩

/-- Composites with identities, as arrows. -/
theorem arrow_mk_comp_of_id {a : Arrow D} {A B Z : D} {f : A ⟶ B} {g : B ⟶ Z}
    (h : Arrow.mk f = a ∧ Arrow.mk g = Arrow.mk (𝟙 a.right) ∨
      Arrow.mk f = Arrow.mk (𝟙 a.left) ∧ Arrow.mk g = a) :
    Arrow.mk (f ≫ g) = a := by
  rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · obtain ⟨e, rfl⟩ := exists_eq_eqToHom_of_arrow_mk hg
    subst e
    rwa [eqToHom_refl, Category.comp_id]
  · obtain ⟨e, rfl⟩ := exists_eq_eqToHom_of_arrow_mk hf
    rwa [arrow_mk_eqToHom_left]

/-- Two isomorphisms which are the images of tuples of morphisms, one of which is an identity in
each slot, compose to the image of the tuple of the others. -/
theorem arrow_mk_trans_eq_map (F : (J → D) ⥤ E) (a : J → Arrow D) {P₁ Q₁ P₂ Q₂ : J → D}
    {f : P₁ ⟶ Q₁} {g : P₂ ⟶ Q₂}
    (h : ∀ j, Arrow.mk (f j) = a j ∧ Arrow.mk (g j) = Arrow.mk (𝟙 (a j).right) ∨
      Arrow.mk (f j) = Arrow.mk (𝟙 (a j).left) ∧ Arrow.mk (g j) = a j)
    {A B Z : E} {u : A ≅ B} {v : B ≅ Z} (hu : Arrow.mk u.hom = Arrow.mk (F.map f))
    (hv : Arrow.mk v.hom = Arrow.mk (F.map g)) :
    Arrow.mk (u ≪≫ v).hom =
      Arrow.mk (F.map ((fun j => (a j).hom) : (fun j => (a j).left) ⟶ fun j => (a j).right)) := by
  obtain rfl : Q₁ = P₂ := funext fun j => by
    rcases h j with ⟨hf, hg⟩ | ⟨hf, hg⟩ <;>
      exact (congrArg (·.right) hf).trans (congrArg (·.left) hg).symm
  obtain rfl : A = F.obj P₁ := congrArg (·.left) hu
  obtain rfl : B = F.obj Q₁ := congrArg (·.right) hu
  obtain rfl : Z = F.obj Q₂ := congrArg (·.right) hv
  rw [Iso.trans_hom, Arrow.mk_injective _ _ hu, Arrow.mk_injective _ _ hv, ← F.map_comp]
  exact congrArg F.mapArrow.obj (SkeinCat.arrow_mk_pi fun j => arrow_mk_comp_of_id (h j))

end Arrows

section Casts

variable {T : DiscSystem} {A : Type*} [Category A] {E : Type*} [Category E]
  {V : DiscSystem.Value T A E} {n : ℕ} {y y' : T.Y n} {X X' : Fin n → A}

/-- Values at equal families before an isomorphism give the same arrow. -/
theorem arrow_mk_cast_trans (he : y = y') (hX : X = X') {Z : E} (x : V.obj y' X' ≅ Z) :
    Arrow.mk (DiscSystem.Value.cast V he hX ≪≫ x).hom = Arrow.mk x.hom :=
  arrow_mk_trans_left ⟨by rw [he, hX], rfl⟩ x

/-- Values at equal families and a renumbering before an isomorphism give the same arrow. -/
theorem arrow_mk_cast_trans_trans (he : y = y') (hX : X = X') {B Z : E} {i : V.obj y' X' ≅ B}
    (hi : ∃ h, i.hom = eqToHom h) (x : B ≅ Z) :
    Arrow.mk (DiscSystem.Value.cast V he hX ≪≫ i ≪≫ x).hom = Arrow.mk x.hom :=
  (arrow_mk_cast_trans he hX _).trans (arrow_mk_trans_left hi x)

/-- An isomorphism before values at equal families and a renumbering gives the same arrow. -/
theorem arrow_mk_trans_cast_trans {Z : E} (x : Z ≅ V.obj y X) (he : y = y') (hX : X = X') {B : E}
    {i : V.obj y' X' ≅ B} (hi : ∃ h, i.hom = eqToHom h) :
    Arrow.mk (x ≪≫ DiscSystem.Value.cast V he hX ≪≫ i).hom = Arrow.mk x.hom :=
  arrow_mk_trans_right x (exists_trans_hom_eq_eqToHom ⟨by rw [he, hX], rfl⟩ hi)

end Casts

section Planes

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {s r : ℕ}

/-- Points inside a copy which are not moved stay the points of the configuration. -/
theorem arrow_mk_inPlanesIn_map_points (c : Canon.DiscConfiguration s r)
    {P Q : Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (j : Fin r)
    (Y : Fin s → C)
    (h : ∀ i, c.target i = j →
      Arrow.mk (f i) = Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (Y i)))) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ c.target (disjoint_configPlane c)).map f j) =
      Arrow.mk (𝟙 ((configPointsIn c k θ hθ).obj Y j)) :=
  (congrArg (SkeinCat.inPlanes k θ
      (SkeinCat.pairwiseDisjoint_fibre c.target (disjoint_configPlane c) j)
        fun _ => le_top).mapArrow.obj
    (SkeinCat.arrow_mk_pi (g := 𝟙 (fun m => (SkeinCat.pointCoupon k θ hθ).obj
      (Y (planeFibre c.target j m).1))) fun m => h _ (planeFibre c.target j m).2)).trans
    (congrArg Arrow.mk (CategoryTheory.Functor.map_id _ _))

/-- A copy which holds one whole disc keeps its morphism. -/
theorem arrow_mk_inPlanesIn_map_whole (c : Canon.DiscConfiguration s r)
    {P Q : Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (j : Fin r) (i : Fin s)
    (hfib : ∀ i', c.target i' = j ↔ i' = i) (ha : c.centre i = 0) (hw : c.scale i = 1) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ c.target (disjoint_configPlane c)).map f j) =
      Arrow.mk (f i) := by
  have hid : (configPlane c i).toFun = id := by
    show configMap (c.centre i) (c.scale i) = id
    rw [ha, hw, configMap_zero_one]
  exact arrow_mk_map_of_eq
    (SkeinCat.inPlanesIn_comp_eval k θ c.target (disjoint_configPlane c) j i hfib hid) f

/-- Two points which are not moved in the first disc are the points of a pair. -/
theorem arrow_mk_inPlanesIn_pair_zero (r : ℕ)
    {P Q : Fin (r + 2) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (a b : C)
    (h₀ : Arrow.mk (f 0) = Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj a)))
    (h₁ : Arrow.mk (f (Fin.succ 0)) = Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj b))) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.pair r).target
        (disjoint_configPlane (Canon.DiscConfiguration.pair r))).map f 0) =
      Arrow.mk (𝟙 ((SkeinCat.pointsOf k θ hθ pairwiseDisjoint_pairPlane fun _ => le_top).obj
        ![a, b])) := by
  let Y : Fin (r + 2) → C := Fin.cons a (Fin.cons b fun _ => a)
  refine (arrow_mk_inPlanesIn_map_points k θ hθ (Canon.DiscConfiguration.pair r) f 0 Y
    fun i hi => ?_).trans (congrArg (fun Z => Arrow.mk (𝟙 Z)) ?_)
  · induction i using Fin.cases with
    | zero => exact h₀
    | succ i =>
      induction i using Fin.cases with
      | zero => exact h₁
      | succ i => exact absurd hi (Fin.succ_ne_zero i)
  · refine (congrArg (fun F => F.obj Y) (configPointsIn_pair_comp_eval k θ hθ r)).trans
      (congrArg (SkeinCat.pointsOf k θ hθ pairwiseDisjoint_pairPlane fun _ => le_top).obj ?_)
    funext m
    fin_cases m <;> rfl

/-- Beside a pair the discs are whole. -/
theorem arrow_mk_inPlanesIn_pair_succ (r : ℕ)
    {P Q : Fin (r + 2) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (q : Fin r) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.pair r).target
        (disjoint_configPlane (Canon.DiscConfiguration.pair r))).map f q.succ) =
      Arrow.mk (f q.succ.succ) :=
  arrow_mk_inPlanesIn_map_whole k θ (Canon.DiscConfiguration.pair r) f q.succ q.succ.succ
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [Canon.DiscConfiguration.pair, (Fin.succ_ne_zero _).symm]
      | succ i => simp [Canon.DiscConfiguration.pair])
    (by simp [Canon.DiscConfiguration.pair]) (by simp [Canon.DiscConfiguration.pair])

/-- An empty first disc has no points. -/
theorem arrow_mk_inPlanesIn_drop_zero (r : ℕ)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.drop r).target
        (disjoint_configPlane (Canon.DiscConfiguration.drop r))).map f 0) =
      Arrow.mk (𝟙 ((SkeinCat.pointsOf k θ hθ pairwiseDisjoint_noPlane (U := ⊤)
        fun _ => le_top).obj Fin.elim0)) := by
  refine (arrow_mk_inPlanesIn_map_points k θ hθ (Canon.DiscConfiguration.drop r) f 0
    (fun _ => 𝟙_ C) fun i hi => absurd hi (Fin.succ_ne_zero i)).trans
      (congrArg (fun Z => Arrow.mk (𝟙 Z)) ?_)
  refine (congrArg (fun F => F.obj fun _ => 𝟙_ C)
    (configPointsIn_drop_comp_eval k θ hθ r)).trans
      (congrArg (SkeinCat.pointsOf k θ hθ pairwiseDisjoint_noPlane fun _ => le_top).obj ?_)
  exact funext fun i => i.elim0

/-- Beside an empty disc the discs are whole. -/
theorem arrow_mk_inPlanesIn_drop_succ (r : ℕ)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (q : Fin r) :
    Arrow.mk ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.drop r).target
        (disjoint_configPlane (Canon.DiscConfiguration.drop r))).map f q.succ) =
      Arrow.mk (f q) :=
  arrow_mk_inPlanesIn_map_whole k θ (Canon.DiscConfiguration.drop r) f q.succ q
    (fun _ => Fin.succ_inj) rfl rfl

/-- The first copy of fusing holds the fork of the first two colours. -/
theorem arrow_mk_fusePlanes_zero_eq (r : ℕ) (a b : C) (X : Fin r → C) :
    Arrow.mk ((fusePlanes k θ hθ r).hom.app (Fin.cons a (Fin.cons b X)) 0) =
      Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app ![a, b]) := by
  refine (arrow_mk_fusePlanes_hom_app_zero k θ hθ r _).trans
    (congrArg (fun Z => Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app Z)) ?_)
  funext m
  fin_cases m <;> rfl

/-- The first copy of forgetting holds the point of the unit. -/
theorem arrow_mk_unitPlanes_zero_eq (r : ℕ) (X : Fin r → C) :
    Arrow.mk ((unitPlanes k θ hθ r).hom.app X 0) =
      Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Fin.elim0) :=
  (arrow_mk_unitPlanes_hom_app_zero k θ hθ r X).trans
    (congrArg (fun Z => Arrow.mk
      ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Z)) (funext fun i => i.elim0))

end Planes

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U) {s r : ℕ}

/-- Objects inside the planes of a family. -/
abbrev inFamily (e : TamePlanes S r) :
    (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤ SkeinCat k θ U :=
  SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
    (planesWithin_postcomp hι e)

/-- Morphisms inside the planes of a family after a configuration. -/
theorem arrow_mk_inFamily_pre (c : Canon.DiscConfiguration s r) (e : TamePlanes S r)
    {P Q : Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) :
    Arrow.mk ((inFamily k θ hι ((DiscSystem.smooth S).pre c e)).map f) =
      Arrow.mk ((inFamily k θ hι e).map
        ((SkeinCat.inPlanesIn k θ c.target (disjoint_configPlane c)).map f)) := by
  refine arrow_mk_map_of_eq (SkeinCat.inPlanesIn_comp_inPlanes k θ
    (pairwiseDisjoint_planeFamily (e.postcomp ι)) (planesWithin_postcomp hι e) c.target
    (disjoint_configPlane c)
    (pairwiseDisjoint_planeFamily (((DiscSystem.smooth S).pre c e).postcomp ι))
    (planesWithin_postcomp hι ((DiscSystem.smooth S).pre c e)) fun i => ?_).symm f
  show planeMap (((e.planes.precomp (spreadConfig c)).postcomp ι).1 i) =
    planeMap ((e.planes.postcomp ι).1 (c.target i)) ∘ configMap (c.centre i) (c.scale i)
  rw [← PlanesInto.precomp_postcomp]
  exact planeMap_precomp _ c i

/-- Morphisms inside the planes of a renumbered family. -/
theorem arrow_mk_inFamily_relabel (σ : Equiv.Perm (Fin r)) (e : TamePlanes S r)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) :
    Arrow.mk ((inFamily k θ hι
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel σ) e)).map f) =
      Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ σ.symm).map f)) :=
  arrow_mk_inPlanes_pre_relabel k θ hι σ e (SkeinCat.arrow_mk_pi fun j =>
    (congrArg (fun i => Arrow.mk (f i)) (σ.symm_apply_apply j)).symm)

/-- **Fusing in two discs commutes.** -/
theorem fuseAt_fuseAt (e : TamePlanes S (r + 2)) (a b c d : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).fuseAt _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
        (X' := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ Canon.swapOuter r)
        (Canon.DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      (pointsOps k θ hθ hι).relabelAt (Canon.swapOuter r) _ _ ≪≫
      (pointsOps k θ hθ hι).fuseAt e (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      DiscSystem.Value.cast (pointsValue k θ hθ hι) ((DiscSystem.smooth S).pair_pair e)
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ Canon.reverseFour r)
        (Canon.DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      (pointsOps k θ hθ hι).relabelAt (Canon.reverseFour r) _ _ ≪≫
      (pointsOps k θ hθ hι).fuseAt _ _ ≪≫
      DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
        (X' := Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ Canon.swapOuter r)
        (Canon.DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      (pointsOps k θ hθ hι).relabelAt (Canon.swapOuter r) _ _ ≪≫
      (pointsOps k θ hθ hι).fuseAt _ _ ≪≫
      DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
        (X' := Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ Canon.swapFirst r)
        (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
      (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) e _ := by
  let ar : Fin (r + 2) → Arrow (SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
    Fin.cases (Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app ![d, c]))
      (Fin.cases (Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app ![a, b]))
        fun q => Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q))))
  have hr := fun {r : ℕ} (τ : Equiv.Perm (Fin r)) g X =>
    exists_relabelAt_hom_eq k θ hθ hι τ g X
  have hu : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).fuseAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapOuter r))
      ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair (r + 1)) e)) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((SkeinCat.inPlanesIn k θ
      (Canon.DiscConfiguration.pair (r + 1)).target (disjoint_configPlane _)).map
        ((Pi.comap _ (Canon.swapOuter r).symm).map ((fusePlanes k θ hθ (r + 2)).hom.app X)))) :=
    fun X => (arrow_mk_pointsOps_fuseAt k θ hθ hι _ X).trans
        ((arrow_mk_inFamily_relabel k θ hι _ _ _).trans
      (arrow_mk_inFamily_pre k θ hι _ _ _))
  have hu' : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).fuseAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapOuter r))
      ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair (r + 1))
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e)))
          X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.pair (r + 1)).target
        (disjoint_configPlane _)).map ((Pi.comap _ (Canon.swapOuter r).symm).map
          ((fusePlanes k θ hθ (r + 2)).hom.app X))))) :=
    fun X => (arrow_mk_pointsOps_fuseAt k θ hθ hι _ X).trans
        ((arrow_mk_inFamily_relabel k θ hι _ _ _).trans
      ((arrow_mk_inFamily_pre k θ hι _ _ _).trans (arrow_mk_inFamily_relabel k θ hι _ _ _)))
  have hv' : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).fuseAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((fusePlanes k θ hθ (r + 1)).hom.app X))) :=
    fun X => (arrow_mk_pointsOps_fuseAt k θ hθ hι _ X).trans
        (arrow_mk_inFamily_relabel k θ hι _ _ _)
  refine Iso.ext (Arrow.mk_injective _ _ (Eq.trans
    (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu _)
      ((arrow_mk_cast_trans_trans _ _ (hr _ _ _) _).trans
          (arrow_mk_pointsOps_fuseAt k θ hθ hι e _)))
    ((arrow_mk_cast_trans_trans _ _ (hr _ _ _) _).trans
      (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu' _)
        ((arrow_mk_cast_trans_trans _ _ (hr _ _ _) _).trans
          ((arrow_mk_trans_cast_trans _ _ _ (hr _ _ _)).trans (hv' _))))).symm))
  · refine Fin.cases (Or.inr ⟨?_, ?_⟩) (Fin.cases (Or.inl ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact arrow_mk_inPlanesIn_pair_zero k θ hθ (r + 1) _ d c
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ (Fin.succ 0))
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ 0)
    · exact arrow_mk_fusePlanes_zero_eq k θ hθ (r + 1) d c _
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ 0).trans
        (arrow_mk_fusePlanes_zero_eq k θ hθ (r + 2) a b _)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ q.succ.succ)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ q.succ
  · refine Fin.cases (Or.inl ⟨?_, ?_⟩) (Fin.cases (Or.inr ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ 0).trans
        (arrow_mk_fusePlanes_zero_eq k θ hθ (r + 2) d c _)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact arrow_mk_inPlanesIn_pair_zero k θ hθ (r + 1) _ a b
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ (Fin.succ 0))
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ 0)
    · exact arrow_mk_fusePlanes_zero_eq k θ hθ (r + 1) a b _
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 2) _ q.succ.succ)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ q.succ

/-- **Forgetting in two discs commutes.** -/
theorem unitAt_unitAt (e : TamePlanes S (r + 2)) (T : Fin r → C) :
    (pointsOps k θ hθ hι).unitAt _ T ≪≫ (pointsOps k θ hθ hι).unitAt e _ =
      DiscSystem.Value.cast (pointsValue k θ hθ hι) ((DiscSystem.smooth S).drop_drop e) rfl ≪≫
        (pointsOps k θ hθ hι).unitAt _ T ≪≫ (pointsOps k θ hθ hι).unitAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons (𝟙_ C) (Fin.cons (𝟙_ C) T) ∘ Canon.swapFirst r)
          (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) e _ := by
  let ar : Fin (r + 2) → Arrow (SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
    Fin.cases
      (Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Fin.elim0))
      (Fin.cases
        (Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Fin.elim0))
        fun q => Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q))))
  have hr := fun {r : ℕ} (τ : Equiv.Perm (Fin r)) g X =>
    exists_relabelAt_hom_eq k θ hθ hι τ g X
  have hu : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.drop (r + 1)) e) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((SkeinCat.inPlanesIn k θ
      (Canon.DiscConfiguration.drop (r + 1)).target (disjoint_configPlane _)).map
        ((unitPlanes k θ hθ r).hom.app X))) :=
    fun X => (arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans (arrow_mk_inFamily_pre k θ hι _ _ _)
  have hu' : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.drop (r + 1))
      ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e))
        X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.drop (r + 1)).target
        (disjoint_configPlane _)).map ((unitPlanes k θ hθ r).hom.app X)))) :=
    fun X => (arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans
        ((arrow_mk_inFamily_pre k θ hι _ _ _).trans
      (arrow_mk_inFamily_relabel k θ hι _ _ _))
  have hv' : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((unitPlanes k θ hθ (r + 1)).hom.app X))) :=
    fun X => (arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans
        (arrow_mk_inFamily_relabel k θ hι _ _ _)
  refine Iso.ext (Arrow.mk_injective _ _ (Eq.trans
    (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu _)
        (arrow_mk_pointsOps_unitAt k θ hθ hι e _))
    ((arrow_mk_cast_trans _ _ _).trans
      (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu' _)
        ((arrow_mk_trans_cast_trans _ _ _ (hr _ _ _)).trans (hv' _)))).symm))
  · refine Fin.cases (Or.inr ⟨?_, ?_⟩) (Fin.cases (Or.inl ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact arrow_mk_inPlanesIn_drop_zero k θ hθ (r + 1) _
    · exact arrow_mk_unitPlanes_zero_eq k θ hθ (r + 1) _
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ 0).trans
        (arrow_mk_unitPlanes_zero_eq k θ hθ r _)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_unitPlanes_hom_app_succ k θ hθ r _ q)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ q.succ
  · refine Fin.cases (Or.inl ⟨?_, ?_⟩) (Fin.cases (Or.inr ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ 0).trans
        (arrow_mk_unitPlanes_zero_eq k θ hθ r _)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact arrow_mk_inPlanesIn_drop_zero k θ hθ (r + 1) _
    · exact arrow_mk_unitPlanes_zero_eq k θ hθ (r + 1) _
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_unitPlanes_hom_app_succ k θ hθ r _ q)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ q.succ

/-- **Fusing and forgetting in two discs commute.** -/
theorem fuseAt_unitAt (e : TamePlanes S (r + 2)) (a b : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).fuseAt _ (Fin.cons a (Fin.cons b T)) ≪≫
        (pointsOps k θ hθ hι).unitAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons (a ⊗ b) (Fin.cons (𝟙_ C) T) ∘ Canon.swapFirst r)
            (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) e _ =
      DiscSystem.Value.cast (pointsValue k θ hθ hι) ((DiscSystem.smooth S).pair_drop e)
          (X' := Fin.cons b (Fin.cons a T) ∘ Canon.swapFirst r)
            (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) _ _ ≪≫
        (pointsOps k θ hθ hι).unitAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons a (Fin.cons b (Fin.cons (𝟙_ C) T)) ∘ Canon.swapOuter r)
            (Canon.DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapOuter r) _ _ ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ C) T))) := by
  let ar : Fin (r + 2) → Arrow (SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
    Fin.cases (Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app ![a, b]))
      (Fin.cases
        (Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Fin.elim0))
        fun q => Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q))))
  have hr := fun {r : ℕ} (τ : Equiv.Perm (Fin r)) g X =>
    exists_relabelAt_hom_eq k θ hθ hι τ g X
  have hu : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).fuseAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.drop (r + 1))
      ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e))
        X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((SkeinCat.inPlanesIn k θ (Canon.DiscConfiguration.drop (r + 1)).target
        (disjoint_configPlane _)).map ((fusePlanes k θ hθ r).hom.app X)))) :=
    fun X => (arrow_mk_pointsOps_fuseAt k θ hθ hι _ X).trans
        ((arrow_mk_inFamily_pre k θ hι _ _ _).trans
      (arrow_mk_inFamily_relabel k θ hι _ _ _))
  have hv : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapFirst r)) e) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((Pi.comap _ (Canon.swapFirst r).symm).map
      ((unitPlanes k θ hθ (r + 1)).hom.app X))) :=
    fun X => (arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans
        (arrow_mk_inFamily_relabel k θ hι _ _ _)
  have hu' : ∀ X, Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
      (Canon.DiscConfiguration.relabel (Canon.swapOuter r))
      ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair (r + 1)) e)) X).hom =
    Arrow.mk ((inFamily k θ hι e).map ((SkeinCat.inPlanesIn k θ
      (Canon.DiscConfiguration.pair (r + 1)).target (disjoint_configPlane _)).map
        ((Pi.comap _ (Canon.swapOuter r).symm).map ((unitPlanes k θ hθ (r + 2)).hom.app X)))) :=
    fun X => (arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans
        ((arrow_mk_inFamily_relabel k θ hι _ _ _).trans
      (arrow_mk_inFamily_pre k θ hι _ _ _))
  refine Iso.ext (Arrow.mk_injective _ _ (Eq.trans
    (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu _)
      ((arrow_mk_trans_cast_trans _ _ _ (hr _ _ _)).trans (hv _)))
    ((arrow_mk_cast_trans_trans _ _ (hr _ _ _) _).trans
      (arrow_mk_trans_eq_map (inFamily k θ hι e) ar ?_ (hu' _)
        ((arrow_mk_cast_trans_trans _ _ (hr _ _ _) _).trans
            (arrow_mk_pointsOps_fuseAt k θ hθ hι e _)))).symm))
  · refine Fin.cases (Or.inl ⟨?_, ?_⟩) (Fin.cases (Or.inr ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ 0).trans
        (arrow_mk_fusePlanes_zero_eq k θ hθ r a b _)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact arrow_mk_inPlanesIn_drop_zero k θ hθ (r + 1) _
    · exact arrow_mk_unitPlanes_zero_eq k θ hθ (r + 1) _
    · exact (arrow_mk_inPlanesIn_drop_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_fusePlanes_hom_app_succ k θ hθ r _ q)
    · exact arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ q.succ
  · refine Fin.cases (Or.inr ⟨?_, ?_⟩) (Fin.cases (Or.inl ⟨?_, ?_⟩) fun q => Or.inl ⟨?_, ?_⟩)
    · exact arrow_mk_inPlanesIn_pair_zero k θ hθ (r + 1) _ a b
        (arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 2) _ (Fin.succ 0))
        (arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 2) _ 0)
    · exact arrow_mk_fusePlanes_zero_eq k θ hθ (r + 1) a b _
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ 0).trans
        (arrow_mk_unitPlanes_zero_eq k θ hθ (r + 2) _)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ 0
    · exact (arrow_mk_inPlanesIn_pair_succ k θ (r + 1) _ q.succ).trans
        (arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 2) _ q.succ.succ)
    · exact arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ q.succ

end RibbonGraphB

end
