/-
External products and the systems that compute pushforward along a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemSections

/-!
# External products and pushforward systems

For modules `M` on `X × Y` and `N` on `Z` the external product of `N` with the restriction of `M`
to `U × Y` is the restriction to `U × (Y × Z)` of the external product `M ⊠ N`, reindexed along
`X × (Y × Z) ⟶ (X × Y) × Z`, naturally in both modules and compatibly with shrinking `U`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.prodReassoc`: the reindexing.
* `AlgebraicGeometry.GradedRingDiagram.sndSystemExternalIso`: the isomorphism of systems.
-/

open CategoryTheory CategoryTheory.Linear TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}

namespace Map

variable (X Y Z) in
/-- The reindexing `X × (Y × Z) ⟶ (X × Y) × Z`. -/
def prodReassoc : Map (X.prod (Y.prod Z)) ((X.prod Y).prod Z) :=
  lift (lift (fst X (Y.prod Z)) ((snd X (Y.prod Z)).comp (fst Y Z)))
    ((snd X (Y.prod Z)).comp (snd Y Z))

theorem prodReassoc_app_tmul (U : P × (Q × R)) (a : X.ring U.1) (b : Y.ring U.2.1)
    (c : Z.ring U.2.2) :
    (prodReassoc X Y Z).app U ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) := by
  show ((a ⊗ₜ[ℂ] ((1 : Y.ring U.2.1) ⊗ₜ[ℂ] (1 : Z.ring U.2.2))) *
      ((1 : X.ring U.1) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (1 : Z.ring U.2.2)))) *
    ((1 : X.ring U.1) ⊗ₜ[ℂ] ((1 : Y.ring U.2.1) ⊗ₜ[ℂ] c)) = _
  simp

theorem bijective_prodReassoc_app (U : P × (Q × R)) :
    Function.Bijective ((prodReassoc X Y Z).app U) := by
  let e := TensorProduct.assoc ℂ (X.ring U.1) (Y.ring U.2.1) (Z.ring U.2.2)
  have h : ((prodReassoc X Y Z).app U).toLinearMap = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => prodReassoc_app_tmul U a b c
  exact (funext (LinearMap.congr_fun h) : ⇑((prodReassoc X Y Z).app U) = e) ▸ e.bijective

variable (X Y Z) in
/-- The functor of opens and weights of `prodReassoc`. -/
abbrev prodReassocFunctor : (X.prod (Y.prod Z)).Site ⥤ ((X.prod Y).prod Z).Site :=
  (prodReassoc X Y Z).siteFunctor bijective_prodReassoc_app

end Map

variable (X Y Z) in
/-- Modules on `(X × Y) × Z` as modules on `X × (Y × Z)`. -/
abbrev reassocModules : ((X.prod Y).prod Z).Modules ⥤ (X.prod (Y.prod Z)).Modules :=
  RightModule.restrict (k := ℂ) (Map.prodReassocFunctor X Y Z)

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

section Eval

variable (M : (X.prod Y).Modules) {S : Finset ι} (hS : S.Nonempty) (V : Q)

/-- The component at a non-empty set of the sections of a value of the system. -/
def sndEval : Tot (sndObj pos M S) V →ₗ[ℂ] Tot M (pos S, V) :=
  (LinearMap.proj (⟨hS⟩ : PLift S.Nonempty)) ∘ₗ sndToCechLin pos V M S

theorem sndEval_totOf (d : ℤ) (x : (sndObj pos M S).obj.obj (⟨V, d⟩ : Y.Site)) :
    sndEval pos M hS V (totOf (sndObj pos M S) V d x) = totOf M (pos S, V) d (sndAt x hS) :=
  sndToCechLin_totOf pos V M S d x ⟨hS⟩

theorem sndEval_smul (b : Y.ring V) (y : Tot (sndObj pos M S) V) :
    sndEval pos M hS V (b • y) =
      (show (X.prod Y).ring (pos S, V) from (1 : X.ring (pos S)) ⊗ₜ[ℂ] b) •
        sndEval pos M hS V y :=
  congrFun ((sndToCech pos V M S).hom.map_smul b y) ⟨hS⟩

theorem sndEval_totRes {V' : Q} (h : V ≤ V') (y : Tot (sndObj pos M S) V) :
    sndEval pos M hS V' (totRes (sndObj pos M S) h y) =
      totRes M (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩)
        (sndEval pos M hS V y) :=
  sndToCech_totRes pos V h M S y hS

theorem sndEval_bijective : Function.Bijective (sndEval pos M hS V) := by
  refine ⟨fun y z h => (sndToCech_bijective pos V M S).1 (valueAt_ext fun _ => h), fun w => ?_⟩
  obtain ⟨y, hy⟩ := (sndToCech_bijective pos V M S).2 (fun _ => w)
  exact ⟨y, congrFun hy ⟨hS⟩⟩

end Eval

namespace External

variable (M : (X.prod Y).Modules) (N : Z.Modules) (S : Finset ι) (A : (Y.prod Z).Site)

/-- Functions of the last two factors as functions on a reindexed product. -/
def sndInclusion (U : P) :
    Y.ring A.pos.1 ⊗[ℂ] Z.ring A.pos.2 →ₗ[ℂ]
      (X.ring U ⊗[ℂ] Y.ring A.pos.1) ⊗[ℂ] Z.ring A.pos.2 :=
  TensorProduct.map (TensorProduct.mk ℂ (X.ring U) (Y.ring A.pos.1) 1) LinearMap.id

theorem prodReassocFunctor_map_siteHom {U U' : P} (hU : U ≤ U') {A B : (Y.prod Z).Site}
    (f : A ⟶ B) :
    ((Map.prodReassocFunctor X Y Z).map (siteHom (X := X) hU f)).1 = sndInclusion B U' f.1 := by
  refine (Map.bijective_prodReassoc_app (U', B.pos)).1 ?_
  refine ((Map.prodReassoc X Y Z).siteFunctor_map_app Map.bijective_prodReassoc_app
    (siteHom (X := X) hU f)).trans ?_
  show (1 : X.ring U') ⊗ₜ[ℂ] f.1 = _
  induction (f.1 : (Y.prod Z).ring B.pos) using TensorProduct.induction_on with
  | zero =>
    exact (TensorProduct.tmul_zero _ _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  | add s t hs ht =>
    refine (TensorProduct.tmul_add _ _ _).trans ((congrArg₂ (· + ·) hs ht).trans ?_)
    exact ((congrArg _ (map_add _ s t)).trans (map_add _ _ _)).symm
  | tmul b c => exact (Map.prodReassoc_app_tmul (U', B.pos) 1 b c).symm

variable {S} in
/-- The component at a non-empty set, on tensors of sections. -/
def evalTmul (hS : S.Nonempty) :
    PairTot (sndObj pos M S) N A.pos →ₗ[ℂ] PairTot M N ((pos S, A.pos.1), A.pos.2) :=
  TensorProduct.map (sndEval pos M hS A.pos.1) LinearMap.id

variable {S} in
theorem evalTmul_totOf (hS : S.Nonempty) (i j : ℤ)
    (x : (sndObj pos M S).obj.obj (⟨A.pos.1, i⟩ : Y.Site))
    (y : N.obj.obj (⟨A.pos.2, j⟩ : Z.Site)) :
    evalTmul pos M N A hS (totOf (sndObj pos M S) A.pos.1 i x ⊗ₜ totOf N A.pos.2 j y) =
      totOf M (pos S, A.pos.1) i (sndAt x hS) ⊗ₜ totOf N A.pos.2 j y := by
  rw [evalTmul, TensorProduct.map_tmul, sndEval_totOf]
  rfl

variable {S} in
theorem evalTmul_mem (hS : S.Nonempty) {z : PairTot (sndObj pos M S) N A.pos}
    (hz : z ∈ weightPart (sndObj pos M S) N A) :
    evalTmul pos M N A hS z ∈
      weightPart M N ((Map.prodReassocFunctor X Y Z).obj (siteAt X (Y.prod Z) (pos S) A)) := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    rw [evalTmul_totOf]
    exact Submodule.subset_span ⟨i, j, sndAt x hS, y, hij, rfl⟩

/-- The comparison of the sections at one open and weight. -/
def systemLin :
    weightPart (sndObj pos M S) N A →ₗ[ℂ]
      ∀ _ : PLift S.Nonempty,
        weightPart M N ((Map.prodReassocFunctor X Y Z).obj (siteAt X (Y.prod Z) (pos S) A)) :=
  LinearMap.pi fun hS => (evalTmul pos M N A hS.down).restrict fun _ hz =>
    evalTmul_mem pos M N A hS.down hz

theorem systemLin_bijective : Function.Bijective (systemLin pos M N S A) := by
  by_cases hS : S.Nonempty
  · let e : Tot (sndObj pos M S) A.pos.1 ≃ₗ[ℂ] Tot M (pos S, A.pos.1) :=
      LinearEquiv.ofBijective _ (sndEval_bijective pos M hS A.pos.1)
    have hinj : Function.Injective (evalTmul pos M N A hS) :=
      (TensorProduct.congr e (LinearEquiv.refl ℂ (Tot N A.pos.2))).injective
    refine ⟨fun z z' h => Subtype.ext (hinj (congrArg Subtype.val (congrFun h ⟨hS⟩))),
      fun w => ?_⟩
    suffices h : ∀ v (hv : v ∈ weightPart M N
        ((Map.prodReassocFunctor X Y Z).obj (siteAt X (Y.prod Z) (pos S) A))),
        ∃ z : weightPart (sndObj pos M S) N A, evalTmul pos M N A hS z.1 = v by
      obtain ⟨z, hz⟩ := h _ (w ⟨hS⟩).2
      exact ⟨z, funext fun _ => Subtype.ext hz⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, rfl⟩ := ha
      obtain ⟨z', rfl⟩ := hb
      exact ⟨z + z', map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨z, rfl⟩ := ha
      exact ⟨c • z, map_smul _ _ _⟩
    | mem a ha =>
      obtain ⟨i, j, x, y, hij, rfl⟩ := ha
      exact ⟨weightTmul (sndObj pos M S) N A hij (fun _ => x) y,
        evalTmul_totOf pos M N A hS i j _ y⟩
  · have h0 : ∀ z : weightPart (sndObj pos M S) N A, z = 0 := fun z => by
      have hT : ∀ y : Tot (sndObj pos M S) A.pos.1, y = 0 := fun y =>
        DirectSum.ext_component ℂ fun d => sndAt_ext fun h => absurd h hS
      refine Subtype.ext ?_
      induction z.1 using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [hT a, TensorProduct.zero_tmul]; rfl
      | add a b ha hb => rw [ha, hb]; exact add_zero _
    exact ⟨fun z z' _ => (h0 z).trans (h0 z').symm,
      fun w => ⟨0, funext fun h => absurd h.down hS⟩⟩

variable {S} in
theorem evalTmul_pairAct (hS : S.Nonempty) (s : Y.ring A.pos.1 ⊗[ℂ] Z.ring A.pos.2)
    (z : PairTot (sndObj pos M S) N A.pos) :
    evalTmul pos M N A hS (pairAct (sndObj pos M S) N A.pos s z) =
      pairAct M N ((pos S, A.pos.1), A.pos.2) (sndInclusion A (pos S) s)
        (evalTmul pos M N A hS z) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    erw [map_zero]
    rfl
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht]
    erw [map_add]
    rfl
  | tmul b c =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      rw [pairAct_tmul, TensorProduct.map_tmul, sndInclusion, TensorProduct.map_tmul]
      erw [pairAct_tmul]
      rw [evalTmul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ ·) (sndEval_smul pos M hS A.pos.1 b x) rfl

variable {S} in
theorem evalTmul_pairRes (hS : S.Nonempty) {B : (Y.prod Z).Site} (h : A.pos ≤ B.pos)
    (z : PairTot (sndObj pos M S) N A.pos) :
    evalTmul pos M N B hS (pairRes (sndObj pos M S) N h z) =
      pairRes M N (show (((pos S, A.pos.1), A.pos.2) : (P × Q) × R) ≤
        ((pos S, B.pos.1), B.pos.2) from ⟨⟨le_rfl, h.1⟩, h.2⟩) (evalTmul pos M N A hS z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [pairRes_tmul, evalTmul, evalTmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      pairRes_tmul, sndEval_totRes]
    rfl

theorem systemLin_naturality {A B : (Y.prod Z).Site} (f : A ⟶ B)
    (z : weightPart (sndObj pos M S) N A) :
    systemLin pos M N S B ((obj (sndObj pos M S) N).obj.map f z) =
      (sndObj pos ((reassocModules X Y Z).obj (obj M N)) S).obj.map f
        (systemLin pos M N S A z) := by
  refine funext fun hS => Subtype.ext ?_
  show evalTmul pos M N B hS.down (pairMap (sndObj pos M S) N f z.1) =
    pairMap M N ((Map.prodReassocFunctor X Y Z).map (siteHom le_rfl f))
      (evalTmul pos M N A hS.down z.1)
  by_cases h : A.pos ≤ B.pos
  · rw [pairMap_of_le _ N f h]
    refine Eq.trans ?_ (pairMap_of_le M N
      ((Map.prodReassocFunctor X Y Z).map (siteHom (X := X) le_rfl f))
      (show (((pos S, A.pos.1), A.pos.2) : (P × Q) × R) ≤ ((pos S, B.pos.1), B.pos.2) from
        ⟨⟨le_rfl, h.1⟩, h.2⟩) _).symm
    rw [prodReassocFunctor_map_siteHom]
    refine (evalTmul_pairAct pos M N B hS.down f.1 _).trans ?_
    exact congrArg (pairAct M N ((pos S, B.pos.1), B.pos.2) (sndInclusion B (pos S) f.1))
      (evalTmul_pairRes pos M N A hS.down h z.1)
  · rw [pairMap, dif_neg h, LinearMap.zero_apply, map_zero, pairMap, dif_neg]
    · rfl
    · exact fun h' => h ⟨h'.1.2, h'.2⟩

/-- The comparison of the sections at one open and weight, as an isomorphism. -/
def systemValueIso :
    ModuleCat.of ℂ (weightPart (sndObj pos M S) N A) ≅
      (sndObj pos ((reassocModules X Y Z).obj (obj M N)) S).obj.obj A :=
  (LinearEquiv.ofBijective _ (systemLin_bijective pos M N S A)).toModuleIso

/-- **The external product of a value of the system.** -/
def systemObjIso :
    obj (sndObj pos M S) N ≅ sndObj pos ((reassocModules X Y Z).obj (obj M N)) S :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (systemValueIso pos M N S)
    fun f => ModuleCat.hom_ext <| LinearMap.ext fun z => systemLin_naturality pos M N S f z)

variable {M N} in
theorem systemObjIso_natural {M' : (X.prod Y).Modules} {N' : Z.Modules} (φ : M ⟶ M')
    (ψ : N ⟶ N') :
    map (sndMap pos φ S) ψ ≫ (systemObjIso pos M' N' S).hom =
      (systemObjIso pos M N S).hom ≫ sndMap pos ((reassocModules X Y Z).map (map φ ψ)) S := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
    ModuleCat.hom_ext (weightPart_ext _ _ fun i j hij x y => ?_)))
  refine sndAt_ext (X := X)
    (M := (reassocModules X Y Z).obj (obj M' N')) fun hS => Subtype.ext ?_
  show evalTmul pos M' N' A hS
      (pairTotMap (sndMap pos φ S) ψ A.pos
        (totOf (sndObj pos M S) A.pos.1 i x ⊗ₜ totOf N A.pos.2 j y)) =
    pairTotMap φ ψ ((pos S, A.pos.1), A.pos.2)
      (evalTmul pos M N A hS (totOf (sndObj pos M S) A.pos.1 i x ⊗ₜ totOf N A.pos.2 j y))
  rw [pairTotMap_totOf, evalTmul_totOf, evalTmul_totOf, pairTotMap_totOf]
  rfl

theorem systemObjIso_trans {S T : Finset ι} (h : S ⊆ T) :
    map (sndTrans pos hpos M h) (𝟙 N) ≫ (systemObjIso pos M N T).hom =
      (systemObjIso pos M N S).hom ≫
        sndTrans pos hpos ((reassocModules X Y Z).obj (obj M N)) h := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
    ModuleCat.hom_ext (weightPart_ext _ _ fun i j hij x y => ?_)))
  refine sndAt_ext (X := X)
    (M := (reassocModules X Y Z).obj (obj M N)) fun hT => Subtype.ext ?_
  show evalTmul pos M N A hT (pairTotMap (sndTrans pos hpos M h) (𝟙 N) A.pos
      (totOf (sndObj pos M S) A.pos.1 i x ⊗ₜ totOf N A.pos.2 j y)) =
    (sndAt ((sndTrans pos hpos ((reassocModules X Y Z).obj (obj M N)) h).hom.app A
      (systemLin pos M N S A (weightTmul (sndObj pos M S) N A hij x y))) hT).1
  rw [pairTotMap_totOf, evalTmul_totOf]
  by_cases hS : S.Nonempty
  · rw [sndTrans_apply pos hpos M h hS hT]
    refine Eq.trans ?_ (congrArg Subtype.val
      (sndTrans_apply pos hpos ((reassocModules X Y Z).obj (obj M N)) h hS hT A _)).symm
    show _ = pairMap M N ((Map.prodReassocFunctor X Y Z).map (siteHom (hpos hS h) (𝟙 A)))
      (evalTmul pos M N A hS (totOf (sndObj pos M S) A.pos.1 i x ⊗ₜ totOf N A.pos.2 j y))
    rw [evalTmul_totOf]
    refine Eq.trans ?_ (pairMap_of_le M N
      ((Map.prodReassocFunctor X Y Z).map (siteHom (X := X) (hpos hS h) (𝟙 A)))
      (show (((pos S, A.pos.1), A.pos.2) : (P × Q) × R) ≤ ((pos T, A.pos.1), A.pos.2) from
        ⟨⟨hpos hS h, le_rfl⟩, le_rfl⟩) _).symm
    rw [prodReassocFunctor_map_siteHom]
    refine Eq.trans ?_ (LinearMap.congr_fun
      (pairAct_one M N ((pos T, A.pos.1), A.pos.2)) _).symm
    refine Eq.trans ?_ (pairRes_tmul M N
      (show (((pos S, A.pos.1), A.pos.2) : (P × Q) × R) ≤ ((pos T, A.pos.1), A.pos.2) from
        ⟨⟨hpos hS h, le_rfl⟩, le_rfl⟩) _ _).symm
    refine congrArg₂ (· ⊗ₜ ·) ?_ (totRes_self _).symm
    refine Eq.trans ?_ (DirectSum.toModule_lof _ _ _).symm
    refine congrArg (totOf M (pos T, A.pos.1) i) ?_
    refine congrArg (fun g => M.obj.map g (sndAt x hS)) ?_
    refine Eq.trans ?_ (homComponent_siteHom A.pos.1 (hpos hS h) le_rfl i).symm
    refine congrArg (siteHom (hpos hS h)) (Subtype.ext ?_)
    exact (homComponent_coe (X := Y) le_rfl
      (show (1 : Y.ring A.pos.1) ∈ Y.piece A.pos.1 (i - i) by
        rw [sub_self]; exact one_mem_piece A.pos.1)).symm
  · rw [sndTrans_apply_of_empty pos hpos M h hS hT, map_zero, TensorProduct.zero_tmul]
    exact (congrArg Subtype.val
      (sndTrans_apply_of_empty pos hpos ((reassocModules X Y Z).obj (obj M N)) h hS hT A _)).symm

end External

open External

variable (X Y Z) in
/-- **The external products of the values of the system are the values of the system of the
external product**, naturally in both modules. -/
def sndSystemExternalIso :
    sndSystem (X := X) (Y := Y) pos hpos ⋙
        (Functor.whiskeringRight _ _ _).obj (externalProduct Y Z) ⋙ flipFunctor _ _ _ ≅
      (externalProduct (X.prod Y) Z ⋙
          (Functor.whiskeringRight _ _ _).obj (reassocModules X Y Z)) ⋙
        (Functor.whiskeringRight _ _ _).obj (sndSystem pos hpos) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun N => NatIso.ofComponents (systemObjIso pos M N)
        fun h => systemObjIso_trans pos hpos M N (leOfHom h))
      fun {N N'} ψ => NatTrans.ext <| funext fun S => by
        show map (𝟙 (sndObj pos M S)) ψ ≫ _ = _
        exact systemObjIso_natural pos S (𝟙 M) ψ)
    fun φ => NatTrans.ext <| funext fun N => NatTrans.ext <| funext fun S =>
      systemObjIso_natural pos S φ (𝟙 N)

end AlgebraicGeometry.GradedRingDiagram

end
