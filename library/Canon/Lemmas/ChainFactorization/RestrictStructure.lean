/-
Restricting structures on singular manifolds along open embeddings.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical.Structure
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.ChainFactorization.CoherentCap

/-!
# Restricting structures along open embeddings

A `B`-structure on a singular manifold `X` restricts along open embeddings into `X`: a basic
over a manifold with an embedding into `X` is a basic over `X`.  For families of singular
manifolds with embeddings of their members into `X` that commute strictly with the embeddings
between them this gives families of `B`-manifolds, naturally in simplices.

## Main definitions

* `ChainFactorization.pushBasics c`: the basics over `σ` map to those over `X` along a strict
  cocone `c` from `σ` to `X`.
* `ChainFactorization.MemberLegs S X`: embeddings into `X` of the members of a simplex of
  families, which commute strictly with it.
* `ChainFactorization.restrictStructure G e g`: the map to families of `B`-manifolds given by a
  functor `G` to families of singular manifolds, embeddings `e` of their members into `X` and a
  structure `g` on `X`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open CoherentNerve InfinityCat SimplicialCategory

noncomputable section

namespace ChainFactorization

theorem sigma_eqToHom_comp {C : Type*} [Category C] {A A' X : C} (h : A = A') (g : A' ⟶ X) :
    (⟨A, eqToHom h ≫ g⟩ : Σ A : C, A ⟶ X) = ⟨A', g⟩ := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

section Push

variable {A : SSet.{1}} {σ : A ⟶ snglrNerve} {X : SnglrInfty}
variable {K : SSet.{1}} {a : K ⟶ A} {H : K ⊗ Δ[1] ⟶ snglrNerve}

/-- Between vertices over `1` a cylinder that ends at `σ` has the values of `σ`. -/
theorem cylinder_top (hH : ι₁ ≫ H = a ≫ σ) {d : SimplexCategoryᵒᵖ} (x : (K ⊗ Δ[1] : SSet.{1}).obj d)
    (i j : ULift.{0} (Fin (d.unop.len + 1))) {d' : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d')
    (hi : thr.{0, 1} (snd K Δ[1]) x i = 1) :
    (⟨(H.app d x).obj ⟨i⟩, (H.app d x).obj ⟨j⟩, ((H.app d x).map ⟨i⟩ ⟨j⟩).app d' w⟩ :
        Σ Y Z : SnglrInfty, (sHom Y Z).obj d') =
      ⟨(σ.app d (a.app d x.1)).obj ⟨i⟩, (σ.app d (a.app d x.1)).obj ⟨j⟩,
        ((σ.app d (a.app d x.1)).map ⟨i⟩ ⟨j⟩).app d' w⟩ := by
  let θ : d.unop ⟶ d.unop := SimplexCategory.Hom.mk
    ⟨fun c => max i.down c, fun _ _ hc => max_le_max le_rfl hc⟩
  have hab : i ≤ j := SimplicialThickening.Path.le (w.obj 0)
  have hθ : ∀ c, i ≤ c → θ.toOrderHom.uliftMap c = c := fun c hc =>
    ULift.ext _ _ (max_eq_right hc)
  have hone : ∀ c, thr.{0, 1} (snd K Δ[1]) ((K ⊗ Δ[1]).map θ.op x) c = 1 := fun c => by
    rw [thr_map]
    refine le_antisymm (Fin.le_last _) ?_
    exact hi.symm.le.trans ((thr (snd K Δ[1]) x).monotone
        (ULift.up_le.2 (le_max_left i.down c.down)))
  have hx : (K ⊗ Δ[1]).map θ.op x = ι₁.app d (K.map θ.op x.1) := by
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
    exact hone ⟨c⟩
  have he : (SimplicialNerve SnglrInfty).map θ.op (H.app d x) =
      (SimplicialNerve SnglrInfty).map θ.op (σ.app d (a.app d x.1)) := by
    refine (NatTrans.naturality_apply H θ.op x).symm.trans ?_
    rw [hx]
    refine (ConcreteCategory.congr_hom (congr_app hH d) (K.map θ.op x.1)).trans ?_
    exact (congrArg (σ.app d) (NatTrans.naturality_apply a θ.op x.1)).trans
      (NatTrans.naturality_apply σ θ.op _)
  have hp : ∀ k, ((Chains.push θ.toOrderHom.uliftMap w).obj k).I = (w.obj k).I := fun k => by
    rw [Chains.push_obj]
    exact (Set.image_congr fun c hc => hθ c ((w.obj k).left_le c hc)).trans (Set.image_id' _)
  refine (map_app_sigma_congr (H.app d x) w (Chains.push θ.toOrderHom.uliftMap w) (hθ i le_rfl)
    (hθ j hab) hp).symm.trans ?_
  refine Eq.trans ?_ (map_app_sigma_congr (σ.app d (a.app d x.1)) w
    (Chains.push θ.toOrderHom.uliftMap w) (hθ i le_rfl) (hθ j hab) hp)
  exact congrArg (fun F : EnrichedFunctor SSet.{0}
    (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) SnglrInfty =>
      (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d' w⟩ :
        Σ Y Z : SnglrInfty, (sHom Y Z).obj d')) he

theorem cylinder_top_obj (hH : ι₁ ≫ H = a ≫ σ) {d : SimplexCategoryᵒᵖ}
    (x : (K ⊗ Δ[1] : SSet.{1}).obj d) (i : ULift.{0} (Fin (d.unop.len + 1)))
    (hi : thr.{0, 1} (snd K Δ[1]) x i = 1) :
    (H.app d x).obj ⟨i⟩ = (σ.app d (a.app d x.1)).obj ⟨i⟩ :=
  congrArg Sigma.fst (cylinder_top hH x i i (Chains.id i (op ⦋0⦌)) hi)

theorem comm_of_sigma_eq {C : Type*} [Category.{0} C] [SimplicialCategory C] {P Q P' Q' X : C}
    {d : SimplexCategoryᵒᵖ} (w : (sHom P Q).obj d) (w' : (sHom P' Q').obj d)
    (h : (⟨P, Q, w⟩ : Σ Y Z : C, (sHom Y Z).obj d) = ⟨P', Q', w'⟩) (hP : P = P') (hQ : Q = Q')
    (g : Q' ⟶ X) (g' : P' ⟶ X) (hw : sComp w' (constSimplex g d) = constSimplex g' d) :
    sComp w (constSimplex (eqToHom hQ ≫ g) d) = constSimplex (eqToHom hP ≫ g') d := by
  subst hP hQ
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact hw

variable (c : StrictCocone σ X)

/-- The morphisms to `X` at the end of a cylinder that ends at `σ`. -/
def topCocone (hH : ι₁ ≫ H = a ≫ σ) : TopCocone H (snd K Δ[1]) X where
  leg d x i hi := eqToHom (cylinder_top_obj hH x i hi) ≫ c.leg d (a.app d x.1) i
  leg_map {d d'} θ x i hi hi' := by
    refine (sigma_eqToHom_comp _ _).trans ?_
    refine Eq.trans ?_ (sigma_eqToHom_comp _ _).symm
    refine Eq.trans ?_ (c.leg_map θ (a.app d x.1) i)
    exact congrArg (fun y => (⟨_, c.leg d' y i⟩ : Σ Y : SnglrInfty, Y ⟶ X))
      (NatTrans.naturality_apply a θ x.1)
  comm d x i j hi hj d' w :=
    comm_of_sigma_eq _ _ (cylinder_top hH x i j w hi) _ _ _ _
      (c.comm d (a.app d x.1) i j d' w)

/-- A cylinder that ends at `σ`, followed by the cocone to `X`, starts where it started. -/
theorem ι₀_nerveMap (hH : ι₁ ≫ H = a ≫ σ) : ι₀ ≫ (topCocone c hH).nerveMap = ι₀ ≫ H := by
  ext d k
  exact (topCocone c hH).nerveMap_app_of_zero _ fun _ => rfl

/-- A cylinder that ends at `σ`, followed by the cocone to `X`, is constant at `X` over `1`. -/
theorem ι₁_nerveMap (hH : ι₁ ≫ H = a ≫ σ) :
    ι₁ ≫ (topCocone c hH).nerveMap = SSet.const (snglrNerve.vertex X) := by
  ext d k
  refine ((topCocone c hH).nerveMap_app_of_one _ fun _ => rfl).trans ?_
  exact congrArg ((SimplicialNerve SnglrInfty).map _) (eq_vertexOf (snglrNerve.vertex X)).symm

end Push

section Basics

variable {A A' : SSet.{1}} {σ : A ⟶ snglrNerve} {X : SnglrInfty}

/-- The basics over `σ` map to the basics over `X` along a strict cocone from `σ` to `X`: the
homotopy from a basic to a manifold of `σ` is followed by the morphism from that manifold to
`X`. -/
def pushBasics (c : StrictCocone σ X) :
    BManifold.basicsOver σ ⟶
      BManifold.basicsOver (yonedaEquiv.symm (snglrNerve.vertex X)) where
  app k := ↾fun x => ⟨((Subtype.val x).1, SSet.const (stdSimplex.obj₀Equiv.symm 0),
    (topCocone c (Subtype.property x).2).nerveMap),
    (ι₀_nerveMap c _).trans (Subtype.property x).1, by
      refine (ι₁_nerveMap c _).trans ?_
      rw [const_comp]
      refine congrArg SSet.const ?_
      rw [SSet.yonedaEquiv_symm_zero]
      exact (InfinityCat.const_app_vertex _ _).symm⟩
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (comp_const _ _).symm
    · rfl

theorem pushBasics_toBsc (c : StrictCocone σ X) :
    pushBasics c ≫ BManifold.basicsOver.toBsc _ = BManifold.basicsOver.toBsc σ :=
  rfl

theorem pushBasics_comap (c : StrictCocone σ X) (f : A' ⟶ A) :
    pushBasics (c.comap f) = BManifold.basicsOver.map f σ ≫ pushBasics c :=
  rfl

theorem pushBasics_congr {σ σ' : A ⟶ snglrNerve} (e : σ = σ') (c : StrictCocone σ X)
    (c' : StrictCocone σ' X)
    (h : ∀ d x i, (⟨_, c.leg d x i⟩ : Σ Y : SnglrInfty, Y ⟶ X) = ⟨_, c'.leg d x i⟩)
    {B : SSet.{1}} (g : BManifold.basicsOver (yonedaEquiv.symm (snglrNerve.vertex X)) ⟶ B) :
    HEq (pushBasics c ≫ g) (pushBasics c' ≫ g) := by
  subst e
  obtain rfl : c = c' := StrictCocone.ext (funext fun d => funext fun x => funext fun i => by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h d x i)
  rfl

end Basics

section Members

variable {J J' : Type} [LinearOrder J] [LinearOrder J'] {X : SnglrInfty}

/-- Embeddings into `X` of the members of the families of a simplex of families, with which the
embeddings between the members commute strictly. -/
def MemberLegs (S : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)
    (X : SnglrInfty) : Type :=
  {e : ∀ (a : J) (i : Fin (S.obj ⟨a⟩).card), (S.obj ⟨a⟩).mem i ⟶ X //
    ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (w : (Chains a b).obj d) (i : Fin (S.obj ⟨a⟩).card)
      (j : Fin (S.obj ⟨b⟩).card)
      (h : SnglrFam.HomSimplex.index ((S.map ⟨a⟩ ⟨b⟩).app d w) i = some j),
      sComp (SnglrFam.HomSimplex.map ((S.map ⟨a⟩ ⟨b⟩).app d w) i j h)
        (constSimplex (e b j) d) = constSimplex (e a i) d}

/-- The embeddings on the simplex restricted along a monotone map. -/
def MemberLegs.comap {S : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam}
    (e : MemberLegs S X) (f : J' →o J) :
    MemberLegs ((SimplicialThickening.functor f).comp SSet S) X :=
  ⟨fun a => e.1 (f a), fun a b d w => e.2 (f a) (f b) d (Chains.push f w)⟩

variable {d : SimplexCategoryᵒᵖ}

/-- The simplices of families with embeddings of their members into `X`. -/
abbrev LegSimplex (X : SnglrInfty) (d : SimplexCategoryᵒᵖ) : Type 1 :=
  Σ S : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
    SnglrFam, MemberLegs S X

/-- The cocone from the marked member of a simplex of marked families to `X`. -/
def markedCocone (m : snglrMarkedNerve.obj d) (e : MemberLegs (snglrMarkedNerve.forget.app d m) X) :
    StrictCocone (yonedaEquiv.symm (snglrMarkedNerve.member.app d m) :
      SSet.stdSimplex.obj d.unop ⟶ snglrNerve) X where
  leg _ u a := e.1 ((stdSimplex.objEquiv u).toOrderHom.uliftMap a)
    (m.obj ⟨(stdSimplex.objEquiv u).toOrderHom.uliftMap a⟩).idx
  leg_map _ _ _ := rfl
  comm _ u _ _ d'' w :=
    e.2 _ _ d'' (Chains.push (stdSimplex.objEquiv u).toOrderHom.uliftMap w) _ _
      ((m.map _ _).app d'' (Chains.push (stdSimplex.objEquiv u).toOrderHom.uliftMap w)).2

/-- Two simplices with embeddings into `X` are equal when their simplices and their embeddings
are. -/
theorem LegSimplex.ext {P P' : LegSimplex X d} (h : P.1 = P'.1)
    (hl : ∀ a, HEq (P.2.1 a) (P'.2.1 a)) : P = P' := by
  obtain ⟨S, e, he⟩ := P
  obtain ⟨S', e', he'⟩ := P'
  change S = S' at h
  subst h
  obtain rfl : e = e' := funext fun a => eq_of_heq (hl a)
  rfl

variable {B : CategoryOfBasics} (g : BManifold.BStructure B X)

/-- The marked member of a simplex with embeddings into `X`, with the structure restricted from
`X`. -/
def memberLift (m : snglrMarkedNerve.obj d) (P : LegSimplex X d)
    (h : snglrMarkedNerve.forget.app d m = P.1) : (BManifold.mfld B).obj d :=
  ⟨yonedaEquiv.symm (snglrMarkedNerve.member.app d m),
    pushBasics (markedCocone m (h ▸ P.2)) ≫ g.1,
    by rw [Category.assoc, g.2, pushBasics_toBsc]⟩

theorem memberLift_congr (m : snglrMarkedNerve.obj d) {P P' : LegSimplex X d} (e : P = P') (h)
    (h') : memberLift g m P h = memberLift g m P' h' := by
  subst e
  rfl

theorem map_memberLift {d' : SimplexCategoryᵒᵖ} (η : d ⟶ d') (m : snglrMarkedNerve.obj d)
    (P : LegSimplex X d) (h : snglrMarkedNerve.forget.app d m = P.1)
    (h' : snglrMarkedNerve.forget.app d' (snglrMarkedNerve.map η m) =
      (SimplicialThickening.functor η.unop.toOrderHom.uliftMap).comp SSet P.1) :
    memberLift g (snglrMarkedNerve.map η m) ⟨_, P.2.comap η.unop.toOrderHom.uliftMap⟩ h' =
      (BManifold.mfld B).map η (memberLift g m P h) := by
  obtain ⟨S, e⟩ := P
  change snglrMarkedNerve.forget.app d m = S at h
  subst h
  have hs : (yonedaEquiv.symm (snglrMarkedNerve.member.app d' (snglrMarkedNerve.map η m)) :
      SSet.stdSimplex.obj d'.unop ⟶ snglrNerve) =
      SSet.stdSimplex.map η.unop ≫ yonedaEquiv.symm (snglrMarkedNerve.member.app d m) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact NatTrans.naturality_apply snglrMarkedNerve.member η m
  refine BManifold.lifts_ext hs ?_
  change HEq (pushBasics (markedCocone (snglrMarkedNerve.map η m) _) ≫ g.1)
    (BManifold.basicsOver.map (SSet.stdSimplex.map η.unop) _ ≫ pushBasics (markedCocone m _) ≫ g.1)
  rw [← Category.assoc (BManifold.basicsOver.map _ _), ← pushBasics_comap]
  exact pushBasics_congr hs _ _ (fun _ _ _ => rfl) g.1

/-- The marked member has a property that all members have. -/
theorem memberLift_mem {Q : ∀ (Y : Type) [TopologicalSpace Y], Prop} (m : snglrMarkedNerve.obj d)
    (P : LegSimplex X d) (h : snglrMarkedNerve.forget.app d m = P.1)
    (hQ : ∀ a i, Q ((P.1.obj a).mem i).space.carrier) :
    memberLift g m P h ∈ (fullSubcomplex (BManifold.mfld B)
      {Y : BManifold B | Q Y.space.carrier}).obj d := fun v => by
  obtain ⟨S, e⟩ := P
  change snglrMarkedNerve.forget.app d m = S at h
  subst h
  change Q (snglrNerve.space ((BManifold.forget B).app _
    ((BManifold.mfld B).map v.op (memberLift g m _ _)))).carrier
  rw [NatTrans.naturality_apply]
  change Q (snglrNerve.space (snglrNerve.map v.op (yonedaEquiv (yonedaEquiv.symm
    (snglrMarkedNerve.member.app d m))))).carrier
  rw [Equiv.apply_symm_apply]
  exact hQ _ _

end Members

/-- A morphism of families commutes with embeddings `e`, `e'` of the members of its ends into
`X`. -/
def IsOver {F F' : SnglrFam} {X : SnglrInfty} (f : F ⟶ F')
    (e : ∀ i : Fin F.card, F.mem i ⟶ X) (e' : ∀ j : Fin F'.card, F'.mem j ⟶ X) : Prop :=
  ∀ (i : Fin F.card) (j : Fin F'.card) (h : SnglrFam.HomSimplex.index f i = some j),
    (SnglrFam.HomSimplex.map f i j h : F.mem i ⟶ F'.mem j) ≫ e' j = e i

theorem IsOver.comp {F F' F'' : SnglrFam} {X : SnglrInfty} {f : F ⟶ F'} {f' : F' ⟶ F''}
    {e : ∀ i : Fin F.card, F.mem i ⟶ X} {e' : ∀ j : Fin F'.card, F'.mem j ⟶ X}
    {e'' : ∀ l : Fin F''.card, F''.mem l ⟶ X} (h : IsOver f e e') (h' : IsOver f' e' e'') :
    IsOver (f ≫ f') e e'' := fun i l hl => by
  obtain ⟨j, hj, hjl⟩ := SnglrFam.exists_of_bind_eq (f := f) (g := f') hl
  rw [← h i j hj, ← h' j l hjl, ← Category.assoc]
  exact congrArg (fun m => CategoryStruct.comp m (e'' l))
    (SnglrFam.compMap_eq f f' hl hj hjl)

theorem IsOver.id {F : SnglrFam} {X : SnglrInfty} (e : ∀ i : Fin F.card, F.mem i ⟶ X) :
    IsOver (𝟙 F) e e := fun i j h => by
  obtain rfl : i = j := Option.some_injective _ h
  exact Category.id_comp (e i)

section Families

variable {D : Type 1} [Category.{0} D] (G : D ⥤ SnglrFam) {X : SnglrInfty}
  (e : ∀ (U : D) (i : Fin (G.obj U).card), (G.obj U).mem i ⟶ X)
  (he : ∀ {U U' : D} (f : U ⟶ U') (i j) (h : SnglrFam.HomSimplex.index (G.map f) i = some j),
    (SnglrFam.HomSimplex.map (G.map f) i j h : (G.obj U).mem i ⟶ (G.obj U').mem j) ≫ e U' j =
      e U i)

/-- A chain of families given by a functor, with its embeddings into `X`. -/
def chainLegs (d : SimplexCategoryᵒᵖ) (k : (nerve D).obj d) : LegSimplex X d :=
  ⟨(nerveMap G ≫ CoherentNerve.ofNerve SnglrFam : nerve D ⟶ snglrTensorNerve).app d k,
    fun a i => e (k.obj a.down) i, by
      intro a b d' w i j h
      have hab : a ≤ b := SimplicialThickening.Path.le (w.obj 0)
      have hh : SnglrFam.HomSimplex.index (G.map (k.map (homOfLE hab))) i = some j := h
      refine Eq.trans ?_ ((sComp_constSimplex (C := SnglrInfty)
        (SnglrFam.HomSimplex.map (G.map (k.map (homOfLE hab))) i j hh :
          (G.obj (k.obj a.down)).mem i ⟶ (G.obj (k.obj b.down)).mem j)
              (e (k.obj b.down) j) d').trans
            (congrArg (fun p => constSimplex p d') (he (k.map (homOfLE hab)) i j hh)))
      rfl⟩

/-- The embeddings of a chain are natural in the simplicial operators. -/
theorem chainLegs_map {d d' : SimplexCategoryᵒᵖ} (η : d ⟶ d') (k : (nerve D).obj d) :
    chainLegs G e @he d' ((nerve D).map η k) =
      ⟨_, (chainLegs G e @he d k).2.comap η.unop.toOrderHom.uliftMap⟩ := by
  refine LegSimplex.ext ?_ fun _ => HEq.rfl
  exact ofOrderFunctor_comp η.unop.toOrderHom.uliftMap (down.{0} _ ⋙ (k ⋙ G))

variable {B : CategoryOfBasics} (g : BManifold.BStructure B X)
  {P : ∀ (Y : Type) [TopologicalSpace Y], Prop} (hP : ∀ U i, P ((G.obj U).mem i).space.carrier)

/-- The map to families of `B`-manifolds given by a functor to families of singular manifolds
and embeddings of their members into `X`: every member has the structure restricted from `X`.  If
the spaces of all members have a property, these are families of `B`-manifolds with the property. -/
def restrictStructure : nerve D ⟶ BManifold.mfldTensor B P where
  app d := TypeCat.ofHom fun k =>
    ⟨(chainLegs G e @he d k).1,
      fun l θ m h => ⟨memberLift g m
          ⟨_, (chainLegs G e @he d k).2.comap θ.unop.toOrderHom.uliftMap⟩ h,
        memberLift_mem g m _ h fun _ i => hP _ i⟩,
      fun l l' θ η m h h' => Subtype.ext <|
        map_memberLift g η m ⟨_, (chainLegs G e @he d k).2.comap θ.unop.toOrderHom.uliftMap⟩ h h',
      fun l θ m h => Equiv.apply_symm_apply _ _⟩
  naturality d d' η := by
    refine ConcreteCategory.hom_ext _ _ fun k => ?_
    refine BManifold.Members.ext'
      (congrArg Sigma.fst (chainLegs_map G e @he η k)) ?_
    intro l θ m h h'
    exact Subtype.ext (memberLift_congr g m
      (congrArg (fun P : LegSimplex X d' =>
        (⟨_, P.2.comap θ.unop.toOrderHom.uliftMap⟩ : LegSimplex X l))
        (chainLegs_map G e @he η k)) h h')

theorem restrictStructure_proj :
    restrictStructure G e @he g hP ≫ BManifold.mfldTensor.proj B P =
      nerveMap (G ⋙ SnglrFam.indexFunctor) := by
  ext d k
  exact CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor _ _

theorem restrictStructure_naturality {D' : Type 1} [Category.{0} D'] (F : D' ⥤ D) :
    nerveMap F ≫ restrictStructure G e @he g hP =
      restrictStructure (F ⋙ G) (fun U i => e (F.obj U) i) (fun f i j h => he (F.map f) i j h)
        g fun U i => hP (F.obj U) i :=
  rfl

end Families

section Vertices

variable {B : CategoryOfBasics} {X : SnglrInfty}

/-- The structure that a `B`-manifold with singular manifold `X` is. -/
def structureOfVertex (x : BManifold B)
    (h : (BManifold.forget B).app (op ⦋0⦌) x = snglrNerve.vertex X) : BManifold.BStructure B X :=
  Eq.rec (motive := fun τ _ => {g : BManifold.basicsOver τ ⟶ B.carrier //
      g ≫ B.toBsc = BManifold.basicsOver.toBsc τ}) x.2
    ((Equiv.eq_symm_apply _).2 h : x.1 = yonedaEquiv.symm (snglrNerve.vertex X))

theorem structureOfVertex_spec (x : BManifold B)
    (h : (BManifold.forget B).app (op ⦋0⦌) x = snglrNerve.vertex X) :
    (⟨yonedaEquiv.symm (snglrNerve.vertex X), structureOfVertex x h⟩ : BManifold B) = x := by
  obtain ⟨σ, g⟩ := x
  have e : σ = yonedaEquiv.symm (snglrNerve.vertex X) := (Equiv.eq_symm_apply _).2 h
  subst e
  rfl

/-- The map of the cylinder on a nerve to the nerve of the product with the interval. -/
def nerveCylinder (D : Type 1) [Category.{0} D] : nerve D ⊗ Δ[1] ⟶ nerve (Fin 2 × D) where
  app _ := ↾fun σt => (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1
  naturality _ _ _ := rfl

end Vertices

end ChainFactorization
