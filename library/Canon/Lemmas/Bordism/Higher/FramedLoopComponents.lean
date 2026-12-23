import Canon.Lemmas.Bordism.Higher.FramedEmptyBoundary
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherCat.LoopingCellIso
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.KanReplacementFunctor

/-!
# The loops over a closed framed manifold form one component

Let `k` be a map from the framed bordisms to a `Γ`-object `B` with Kan levels whose space of
objects at `⟨0⟩` is weakly contractible.  Two loops of `B` at one object that are the same closed
framed manifold lie in one component of the looping: their cells lie in one component of the
bordisms with empty boundary, and the loop of objects that joins their two base objects becomes
null-homotopic in `B`.

## Main results

* `HigherBord.π₀_mk_eq_of_isLoopImage`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace HigherCat

/-- A componentwise inclusion is injective on components. -/
theorem IsComponentwiseMono.injective_mapπ₀ {A B : SSet.{w}} {f : A ⟶ B}
    (hf : IsComponentwiseMono f) : Function.Injective (SSet.mapπ₀ f) := by
  intro a a' h
  obtain ⟨a₀, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨r, hr, -⟩ := hf.exists_retraction a₀
  have e := congrArg (SSet.mapπ₀ r) h
  rwa [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hr, SSet.mapπ₀_id_apply,
    SSet.mapπ₀_id_apply] at e

/-- Lifting to a larger universe keeps vertices in one component. -/
theorem π₀_mk_uliftUp_eq {X : SSet.{0}} {a b : X _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (X := SSet.uliftFunctor.{w, 0}.obj X) (ULift.up a) =
      SSet.π₀.mk (X := SSet.uliftFunctor.{w, 0}.obj X) (ULift.up b) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    exact SSet.π₀.sound (SSet.Edge.mk (X := SSet.uliftFunctor.{w, 0}.obj X) (ULift.up e.edge)
      (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end HigherCat

namespace HigherBord

variable {n : ℕ} [NeZero n] {W : Type} [TopologicalSpace W] [T2Space W]
  [SecondCountableTopology W] [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
  [CompactSpace W] [BoundarylessManifold (𝓡∂ n) W]
  {F : (x : W) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- Two loops of framed bordisms over one closed framed manifold have cells in one component
of the bordisms with empty boundary. -/
theorem π₀_mk_emptyBoundary_eq
    {q q' : ((emptyBoundary n (extendedFrGamma.{w} n)).obj (1 : ℕ)).obj
      (op (loopIndex n (zeroIndex 1))) _⦋0⦌}
    (hq : PBordFrGamma.IsClosedFramedManifold (K := fun b => loopIndex n (zeroIndex 1) (loopDir b))
      (ULift.down q.1) W F)
    (hq' : PBordFrGamma.IsClosedFramedManifold (K := fun b => loopIndex n (zeroIndex 1) (loopDir b))
      (ULift.down q'.1) W F) :
    SSet.π₀.mk q = SSet.π₀.mk q' := by
  have hlevel : ∀ K : Fin n → SimplexCategory, K = (fun _ => ⦋1⦌) →
      ∀ p p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
        PBordFrGamma.IsClosedFramedManifold p W F → PBordFrGamma.IsClosedFramedManifold p' W F →
          SSet.π₀.mk p = SSet.π₀.mk p' := by
    rintro _ rfl p p' hp hp'
    exact π₀_mk_eq_of_isClosedFramedManifold hp hp'
  refine (extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (1 : ℕ) _).injective_mapπ₀ ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_uliftUp_eq (hlevel _ (loopIndex_loopDir _) _ _ hq hq')

omit [NeZero n] in
/-- The empty tuples of framed bordisms form weakly contractible levels. -/
theorem extendedFrGamma.isWeakEquivalence_toUnit_zero
    (M : (Fin (1 + n) → SimplexCategory)ᵒᵖ) (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    IsWeakEquivalence (toUnit (((extendedFrGamma.{w} n).obj (0 : ℕ)).obj M)) :=
  isWeakEquivalence_toUnit_of_homotopy ((extendedFrGamma.contraction e).homotopy M) _
    ((extendedFrGamma.contraction e).incl_zero M) ((extendedFrGamma.contraction e).incl_one M)

omit [NeZero n] in
/-- The empty tuples of framed bordisms form one component. -/
theorem π₀_mk_emptyTuple_eq (e e' : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (X := ((extendedFrGamma.{w} n).obj (0 : ℕ)).obj (op (zeroIndex (1 + n)))) e =
      SSet.π₀.mk e' :=
  π₀_mk_eq_of_isWeakEquivalence_toUnit
    (extendedFrGamma.isWeakEquivalence_toUnit_zero (op (zeroIndex (1 + n))) e) e e'

/-- Two loops that are one closed framed manifold lie in one component of the looping, when the
levels of the target are Kan complexes and its space of objects at `⟨0⟩` is weakly
contractible. -/
theorem π₀_mk_eq_of_isLoopImage {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : frGammaLift.{w} n ⟶ B) (kB : ∀ m M, SSet.KanComplex ((B.obj m).obj M))
    (hB : IsWeakEquivalence (toUnit ((B.obj (0 : ℕ)).obj (op fun _ => ⦋0⦌))))
    {b : (B.obj (0 : ℕ)).Obj}
    {γ γ' : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj}
    (hγ : PBordFrGamma.IsLoopImage k γ W F)
    (hγ' : PBordFrGamma.IsLoopImage k γ' W F) :
    SSet.π₀.mk γ = SSet.π₀.mk γ' := by
  obtain ⟨e, he, γ₀, hcl, hγ⟩ := hγ
  obtain ⟨e', he', γ₀', hcl', hγ'⟩ := hγ'
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{w}
  let A := extendedFrGamma.{w} n
  let T : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + n) :=
    (B ⋙ NUpleSimplicialSpace.extensionFunctor n) ⋙ renumberFunctor n
  let Z : A ⟶ T := Functor.whiskerRight
    (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n)) (renumberFunctor n)
  let E₀ := (emptyBoundary n A).obj (1 : ℕ)
  let incl := (emptyBoundaryIncl n A).app (1 : ℕ)
  let E : NUpleSimplicialSpace.{w} (1 + n) := E₀ ⋙ R
  let T₁ := T.obj (1 : ℕ)
  let RT : NUpleSimplicialSpace.{w} (1 + n) := T₁ ⋙ R
  let ηE : E₀ ⟶ E := Functor.whiskerLeft E₀ η
  let ηT : T₁ ⟶ RT := Functor.whiskerLeft T₁ η
  let W₁ : E ⟶ RT := Functor.whiskerRight (incl ≫ Z.app (1 : ℕ)) R
  have hηW : ηE ≫ W₁ = (incl ≫ Z.app (1 : ℕ)) ≫ ηT :=
    NatTrans.ext (funext fun M => (η.naturality ((incl ≫ Z.app (1 : ℕ)).app M)).symm)
  have kE : ∀ M, SSet.KanComplex (E.obj M) := fun M => hR _
  have kT : ∀ M, SSet.KanComplex (T₁.obj M) := fun M => kB _ _
  have kRT : ∀ M, SSet.KanComplex (RT.obj M) := fun M => hR _
  let K₀ : Fin 1 → SimplexCategory := zeroIndex 1
  have hE : ∀ x : E.Obj, Function.Injective (SSet.mapπ₀ (iteratedLooping.toCell n E x K₀)) :=
    fun x => ((isWeakEquivalence_toCell n E x kE (fun L i hi hL _ =>
      IsWeakEquivalence.of_comp_left (hη (E₀.obj (op L)))
        ((congrArg IsWeakEquivalence (toUnit_unique (η.app (E₀.obj (op L)) ≫ toUnit _) _)).mpr
          (isWeakEquivalence_toUnit_emptyBoundary A (extendedFrGamma.contraction e)
            (1 : ℕ) L i hi hL))) K₀).bijective_mapπ₀).1
  -- the base objects
  let Z₀ := op (zeroIndex (1 + n))
  let u : (A.obj (0 : ℕ)).obj Z₀ ⟶ E₀.obj Z₀ := (emptyBoundaryUnit n A (1 : ℕ)).app Z₀
  let κ : (A.obj (0 : ℕ)).obj Z₀ ⟶ (T.obj (0 : ℕ)).obj Z₀ := (Z.app (0 : ℕ)).app Z₀
  let t : (T.obj (0 : ℕ)).obj Z₀ ⟶ T₁.obj Z₀ := (T.map (SegalGamma.unitHom (1 : ℕ))).app Z₀
  have hut : u ≫ (incl ≫ Z.app (1 : ℕ)).app Z₀ = κ ≫ t :=
    congrArg (fun f => f.app Z₀) (Z.naturality (SegalGamma.unitHom (1 : ℕ)))
  let base : ∀ e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj, E₀.Obj := fun e =>
    gammaBase (emptyBoundary n A) (emptyBoundaryObj n A e) (1 : ℕ)
  let bT : (T.obj (0 : ℕ)).Obj := b
  let y : RT.Obj := objMap ηT (gammaBase T bT (1 : ℕ))
  have hbase : ∀ e₁, ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₁ = b →
      objMap W₁ (objMap ηE (base e₁)) = y := by
    intro e₁ h₁
    refine (congrArg (fun f => objMap f (base e₁)) hηW).trans ?_
    exact congrArg (objMap ηT) (objMap_app_gammaBase_of_eq Z h₁ (1 : ℕ))
  -- the lifts of the loops and their cells
  have hlift : ∀ (e₁ : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj)
      (h₁ : ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₁ = b)
      (δ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
        e₁).obj (1 : ℕ)).Obj),
      PBordFrGamma.IsClosedFramedManifold
        (ULift.down ((iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) δ)) W F →
      ∃ z : SSet.π₀ ((iteratedLooping n E (objMap ηE (base e₁))).obj (op K₀)),
        (∃ q : E₀.obj (op (loopIndex n K₀)) _⦋0⦌,
          PBordFrGamma.IsClosedFramedManifold (K := fun b => loopIndex n K₀ (loopDir b))
            (ULift.down q.1) W F ∧
          SSet.mapπ₀ (iteratedLooping.toCell n E (objMap ηE (base e₁)) K₀) z =
            SSet.mapπ₀ (η.app _) (SSet.π₀.mk q)) ∧
        SSet.mapπ₀ ((iteratedLoopingMap n W₁ (hbase e₁ h₁)).app (op K₀)) z =
          SSet.mapπ₀ ((iteratedLoopingMap n ηT (rfl : objMap ηT _ = y)).app (op K₀))
            (SSet.π₀.mk (objMap ((nFoldLoopGammaMap n
              (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n)) h₁).app
                (1 : ℕ)) δ)) := by
    intro e₁ h₁ δ hδ
    have hinc : objMap incl (base e₁) = gammaBase A e₁ (1 : ℕ) := rfl
    obtain ⟨z₀, hz₀⟩ := (bijective_iteratedLoopingMap_app n incl
      (fun M => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (1 : ℕ) M)
      (isFull_emptyBoundaryIncl A (1 : ℕ)) hinc K₀ ⦋0⦌).2 δ
    have hq := congrArg (fun f => f.app (op ⦋0⦌) z₀)
      (iteratedLoopingMap_app_comp_toCell n incl hinc K₀)
    have hcl : PBordFrGamma.IsClosedFramedManifold (K := fun b => loopIndex n K₀ (loopDir b))
        (ULift.down ((iteratedLooping.toCell n E₀ (base e₁) K₀).app (op ⦋0⦌) z₀).1) W F := by
      have h' : ((iteratedLooping.toCell n E₀ (base e₁) K₀).app (op ⦋0⦌) z₀).1 =
          (iteratedLooping.toCell n (A.obj (1 : ℕ)) (gammaBase A e₁ (1 : ℕ)) K₀).app (op ⦋0⦌) δ :=
        hq.symm.trans (congrArg
          ((iteratedLooping.toCell n (A.obj (1 : ℕ)) (gammaBase A e₁ (1 : ℕ)) K₀).app
            (op ⦋0⦌)) hz₀)
      rw [h']
      exact hδ
    refine ⟨SSet.mapπ₀ ((iteratedLoopingMap n ηE rfl).app (op K₀)) (SSet.π₀.mk z₀),
      ⟨_, hcl, ?_⟩, ?_⟩
    · rw [← SSet.mapπ₀_comp_apply, iteratedLoopingMap_app_comp_toCell, SSet.mapπ₀_comp_apply,
        SSet.mapπ₀_mk]
      rfl
    · have hz : objMap ((incl ≫ Z.app (1 : ℕ)) ≫ ηT) (base e₁) = y :=
        congrArg (objMap ηT) (objMap_app_gammaBase_of_eq Z h₁ (1 : ℕ))
      have hiz : objMap (incl ≫ Z.app (1 : ℕ)) (base e₁) = gammaBase T bT (1 : ℕ) :=
        objMap_app_gammaBase_of_eq Z h₁ (1 : ℕ)
      refine (mapπ₀_iteratedLoopingMap_comp hηW rfl (hbase e₁ h₁) hz _ _).trans ?_
      refine (mapπ₀_iteratedLoopingMap_comp rfl hiz rfl hz _ _).symm.trans (congrArg _ ?_)
      refine (mapπ₀_iteratedLoopingMap_comp rfl hinc (objMap_app_gammaBase_of_eq Z h₁ (1 : ℕ))
        hiz _ _).symm.trans ?_
      exact congrArg (fun v => SSet.π₀.mk ((((iteratedLoopingMap n (Z.app (1 : ℕ))
        (objMap_app_gammaBase_of_eq Z h₁ (1 : ℕ) :
          objMap (Z.app (1 : ℕ)) (gammaBase A e₁ (1 : ℕ)) = gammaBase T bT (1 : ℕ))).app
            (op K₀))).app (op ⦋0⦌) v)) hz₀
  obtain ⟨z, ⟨q, hq, hzq⟩, hz⟩ := hlift e he γ₀ hcl
  obtain ⟨z', ⟨q', hq', hzq'⟩, hz'⟩ := hlift e' he' γ₀' hcl'
  replace hz := hz.trans (congrArg (fun v => SSet.mapπ₀
    ((iteratedLoopingMap n ηT (rfl : objMap ηT _ = y)).app (op K₀)) (SSet.π₀.mk v)) hγ)
  replace hz' := hz'.trans (congrArg (fun v => SSet.mapπ₀
    ((iteratedLoopingMap n ηT (rfl : objMap ηT _ = y)).app (op K₀)) (SSet.π₀.mk v)) hγ')
  -- a path between the two base objects, and the square that its image bounds
  have := hR ((A.obj (0 : ℕ)).obj Z₀)
  obtain ⟨c₀, hc₀, hc₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge
    ((η.app ((A.obj (0 : ℕ)).obj Z₀)).app (op ⦋0⦌) e) ((η.app _).app (op ⦋0⦌) e')).2
    (nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (η.app ((A.obj (0 : ℕ)).obj Z₀))) (π₀_mk_emptyTuple_eq e e')).trans
        (SSet.mapπ₀_mk _ _))))
  let b₀ : Δ[0] ⟶ R.obj ((T.obj (0 : ℕ)).obj Z₀) := SSet.const ((η.app _).app (op ⦋0⦌) b)
  have hend : ∀ e₁, ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₁ = b →
      SSet.const ((η.app ((A.obj (0 : ℕ)).obj Z₀)).app (op ⦋0⦌) e₁) ≫ R.map κ = b₀ := by
    intro e₁ h₁
    rw [SSet.const_comp]
    refine congrArg SSet.const ((congrArg (fun f => f.app (op ⦋0⦌) e₁) (η.naturality κ)).symm.trans
      ?_)
    exact congrArg ((η.app _).app (op ⦋0⦌)) h₁
  have := hR ((T.obj (0 : ℕ)).obj Z₀)
  obtain ⟨Γ₀, hΓ₀, hΓ₁, hΓs⟩ := pathSpace.exists_square (Z := R.obj ((T.obj (0 : ℕ)).obj Z₀))
    (IsWeakEquivalence.of_comp_left (hη _)
      (by
        rw [toUnit_unique (η.app ((T.obj (0 : ℕ)).obj Z₀) ≫ toUnit _) (toUnit _)]
        exact hB))
    b₀ (c₀ ≫ (ihom Δ[1]).map (R.map κ)) (fun i => by
      rw [Category.assoc, pathSpace.map_ev, ← Category.assoc]
      fin_cases i
      · exact (congrArg (fun f => CategoryStruct.comp f (R.map κ)) hc₀).trans (hend e he)
      · exact (congrArg (fun f => CategoryStruct.comp f (R.map κ)) hc₁).trans (hend e' he'))
  let c : (pathUple E).Obj := SSet.yonedaEquiv (c₀ ≫ (ihom Δ[1]).map (R.map u))
  let Γ : (pathUple (pathUple RT)).Obj :=
    SSet.yonedaEquiv (Γ₀ ≫ (ihom Δ[1]).map ((ihom Δ[1]).map (R.map t)))
  have hmap : ∀ {X Y : NUpleSimplicialSpace.{w} (1 + n)} (g : X ⟶ Y) (f : Δ[0] ⟶ X.obj Z₀),
      objMap g (SSet.yonedaEquiv f) = SSet.yonedaEquiv (f ≫ g.app Z₀) := fun g f =>
    (SSet.yonedaEquiv_comp f (g.app Z₀)).symm
  have hc : ∀ i e₁, c₀ ≫ pathSpace.ev _ i =
        SSet.const ((η.app ((A.obj (0 : ℕ)).obj Z₀)).app (op ⦋0⦌) e₁) →
      objMap (pathUple.ev E i) c = objMap ηE (base e₁) := by
    intro i e₁ h₁
    refine (hmap _ _).trans ?_
    refine (congrArg SSet.yonedaEquiv (?_ : _ = SSet.const
      ((R.map u).app (op ⦋0⦌) ((η.app _).app (op ⦋0⦌) e₁)))).trans ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (c₀ ≫ ·) (pathSpace.map_ev (R.map u) i)).trans ?_
      rw [← Category.assoc, h₁, SSet.const_comp]
    · rw [SSet.yonedaEquiv_const]
      exact (congrArg (fun f => f.app (op ⦋0⦌) e₁) (η.naturality u)).symm
  have hy : b₀ ≫ R.map t = SSet.const y := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) b) (η.naturality t)).symm
  have hcst : SSet.yonedaEquiv ((b₀ ≫ pathSpace.const _) ≫ (ihom Δ[1]).map (R.map t)) =
      objMap (pathUple.const RT) y := by
    rw [Category.assoc, pathSpace.const_map, ← Category.assoc, hy]
    exact (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)
  have key := mapπ₀_iteratedLoopingMap_eq kRT kE W₁ hE (hbase e he) (hbase e' he') c
    (hc 0 e hc₀) (hc 1 e' hc₁) Γ
    (by
      refine (hmap _ _).trans (Eq.trans ?_ (hmap (pathUple.map W₁) _).symm)
      refine congrArg SSet.yonedaEquiv ?_
      show (Γ₀ ≫ (ihom Δ[1]).map ((ihom Δ[1]).map (R.map t))) ≫ pathSpace.ev _ 0 =
        (c₀ ≫ (ihom Δ[1]).map (R.map u)) ≫
          (ihom Δ[1]).map (R.map ((incl ≫ Z.app (1 : ℕ)).app Z₀))
      simp only [Category.assoc, pathSpace.map_ev, reassoc_of% hΓ₀, ← Functor.map_comp, hut])
    (by
      refine (hmap _ _).trans (Eq.trans ?_ hcst)
      refine congrArg SSet.yonedaEquiv ?_
      show (Γ₀ ≫ (ihom Δ[1]).map ((ihom Δ[1]).map (R.map t))) ≫ pathSpace.ev _ 1 = _
      simp only [Category.assoc, pathSpace.map_ev, reassoc_of% hΓ₁])
    (fun i => by
      refine (hmap _ _).trans (Eq.trans ?_ hcst)
      refine congrArg SSet.yonedaEquiv ?_
      show (Γ₀ ≫ (ihom Δ[1]).map ((ihom Δ[1]).map (R.map t))) ≫
        (ihom Δ[1]).map (pathSpace.ev _ i) = _
      rw [Category.assoc, ← Functor.map_comp, pathSpace.map_ev, Functor.map_comp,
        ← Category.assoc, hΓs])
    z z' (hzq.trans ((congrArg _ (π₀_mk_emptyBoundary_eq hq hq')).trans hzq'.symm))
  rw [hz, hz'] at key
  exact (isWeakEquivalence_iteratedLoopingMap_app n ηT (rfl : objMap ηT _ = y) kT kRT
    (fun M => hη _) (op K₀)).bijective_mapπ₀.1 key

end HigherBord
