import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FamilyValues

/-!
# The linear functor at a kernel of a family of integral transforms

The linear functor `T_x` at a kernel `x` of a family with operations sends an object `b` over
`[0]` to `ψ b ⊗ x`, naturally, and at a face pair the action on it is the one on `ψ b` followed by
the associator.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main results

* `InfinityCat.transformFamily.Operations.exists_valueIsoAt`
* `InfinityCat.map_homMk_of_edge_eq`: functors on homotopy categories and edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory leftModuleOfFunctor

/-- A functor out of a homotopy category on edges with equal simplices. -/
theorem map_homMk_of_edge_eq {X : SSet.{u}} {M : Type*} [Category M]
    (F : ((truncation 2).obj X).HomotopyCategory ⥤ M) {a b a' b' : X _⦋0⦌} (e : Edge a b)
    (e' : Edge a' b') (h : e.edge = e'.edge) :
    ∃ (ha : a = a') (hb : b = b'), F.map (HomotopyCategory.homMk e.toTruncated) =
      eqToHom (congrArg (fun z => F.obj (HomotopyCategory.mk z)) ha) ≫
        F.map (HomotopyCategory.homMk e'.toTruncated) ≫
          eqToHom (congrArg (fun z => F.obj (HomotopyCategory.mk z)) hb.symm) := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl := Edge.ext h
  exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The face law transported along identities. -/
private theorem face_transport {M : Type*} [Category M] [MonoidalCategory M] {V V' E₀ E₀' P W V₀ V₀'
    Q x : M} {a : V ⟶ E₀ ⊗ V₀} {a' : V' ⟶ E₀' ⊗ V₀'} {h : V = V'} {hE : E₀ = E₀'} {h₀ : V₀ = V₀'}
    (ha : eqToHom h ≫ a' = a ≫ (eqToHom hE ⊗ₘ eqToHom h₀)) {hP : E₀' = P} {u : V' ⟶ W ⊗ x}
    {u₀ : V₀' ⟶ Q ⊗ x} {aψ : W ⟶ P ⊗ Q}
    (hf : a' ≫ eqToHom hP ▷ _ ≫ P ◁ u₀ = u ≫ aψ ▷ x ≫ (α_ _ _ _).hom) :
    a ≫ eqToHom (hE.trans hP) ▷ V₀ ≫ P ◁ (eqToHom h₀ ≫ u₀) =
      (eqToHom h ≫ u) ≫ aψ ▷ x ≫ (α_ _ _ _).hom := by
  subst h hE h₀ hP
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom_id,
    Category.comp_id, id_whiskerRight] at ha hf ⊢
  rw [← ha]
  exact hf

/-- An identity and its inverse in the middle of a composite cancel. -/
private theorem cancel_middle {M : Type*} [Category M] {W X Y Z Y' : M} {h : W = X} {f : X ⟶ Y}
    {k : Y = Y'} {k' : Y' = Y} {g : Y ⟶ Z} :
    (eqToHom h ≫ f ≫ eqToHom k) ≫ eqToHom k' ≫ g = eqToHom h ≫ f ≫ g := by
  subst h k
  simp

namespace leftModuleOfFunctor

variable {D : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g : A ⟶ associativeMonoidalTotal D.proj}

/-- Face pairs with equal edges have the same action. -/
theorem actionIso_congr (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g)
    (hp : IsCoCartesianFibration p)
    {y y' : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ v₀' v₁' : (tensoredUnderlying p
      (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u}) _⦋0⦌}
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁)
    (E' : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y' v₀' v₁')
    (e₀ : E.face₀.edge = E'.face₀.edge) (e₁ : E.face₁.edge = E'.face₁.edge) :
    ∃ hy h₀ h₁, eqToHom h₁ ≫ (actionIso hg hp E').hom = (actionIso hg hp E).hom ≫
      ((eqToHom hy : (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ y)) ⟶
          (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ y'))) ⊗ₘ
        (eqToHom h₀ : (markedColours hg.1).obj (HomotopyCategory.mk v₀) ⟶
          (markedColours hg.1).obj (HomotopyCategory.mk v₀'))) := by
  obtain rfl : y = y' :=
    Subtype.ext (E.face₀.src_eq.symm.trans ((congrArg _ e₀).trans E'.face₀.src_eq))
  obtain rfl : v₀ = v₀' :=
    Subtype.ext (E.face₀.tgt_eq.symm.trans ((congrArg _ e₀).trans E'.face₀.tgt_eq))
  obtain rfl : v₁ = v₁' :=
    Subtype.ext (E.face₁.tgt_eq.symm.trans ((congrArg _ e₁).trans E'.face₁.tgt_eq))
  obtain rfl : E = E' := by
    cases E; cases E'
    obtain rfl := Edge.ext e₀
    obtain rfl := Edge.ext e₁
    rfl
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.comp_id]

end leftModuleOfFunctor

namespace transformFamily.Operations

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {E : SymmetricMonoidalInfinityCategory.{u}} {g : A ⟶ associativeMonoidalTotal E.proj}
  {ψ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
  {T : Domain qB f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
  (O : Operations p ψ T)

/-- The linear functor at a kernel, at an object. -/
theorem lift_const_app_vertex (v : (leftModuleOfFunctor qB f) _⦋0⦌)
    (x : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌) :
    (lift (𝟙 (leftModuleOfFunctor qB f)) (SSet.const x) ≫ T).app _ v =
      T.app _ (show (Domain qB f E) _⦋0⦌ from (v, x)) :=
  congrArg (T.app _) (Prod.ext rfl (const_app_vertex x v))

/-- The linear functor at a kernel, at an edge. -/
theorem lift_const_app_edge (e : (leftModuleOfFunctor qB f) _⦋1⦌)
    (x : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌) :
    (lift (𝟙 (leftModuleOfFunctor qB f)) (SSet.const x) ≫ T).app _ e =
      T.app _ (show (Domain qB f E) _⦋1⦌ from (e, (Edge.id x).edge)) :=
  congrArg (T.app _) (Prod.ext rfl ((const_app_one x e).trans rfl))

include O in
/-- **The values of the linear functor at a kernel.** -/
theorem exists_valueIsoAt
    (hψ : ψ ≫ toAlgebra (associativeMonoidal E.proj) g = toAlgebra qB f)
    (hT : T ≫ toAlgebra (associativeMonoidal E.proj) g = fst _ _ ≫ toAlgebra qB f)
    (hg : IsMonoidalFunctor p (associativeMonoidal E.proj) g) (hp : IsCoCartesianFibration p)
    (hψc : ∀ e, IsCoCartesianEdge (toAlgebra qB f ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal E.proj) g ≫ p) (ψ.app _ e))
    (x : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
    (hTx : IsLinearFunctor p (toAlgebra qB f) (toAlgebra (associativeMonoidal E.proj) g)
      (lift (𝟙 _) (SSet.const x) ≫ T)) :
    ∃ ω : ∀ v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌,
        (markedColours hg.1).obj (HomotopyCategory.mk (hTx.underlying.app _ v)) ≅
          (markedColours hg.1).obj
              (HomotopyCategory.mk ((fibreMap ψ (marked_comp hψ) _).app _ v)) ⊗
            (assocColours E).obj (HomotopyCategory.mk x),
      (∀ {v v' : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌} (e : Edge v v'),
        (markedColours hg.1).map (HomotopyCategory.homMk (e.map hTx.underlying).toTruncated) ≫
            (ω v').hom =
          (ω v).hom ≫ (markedColours hg.1).map (HomotopyCategory.homMk
            (e.map (fibreMap ψ (marked_comp hψ) _)).toTruncated) ▷ _) ∧
      (∀ (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌), ∃ h,
        (ω v).hom = eqToHom h ≫ (valueIso O hψ hT hg v x).hom) ∧
      ∀ {y : (fibre (toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
        {v₀ v₁ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌}
        (F : FacePair (toAlgebra qB f ≫ p) y v₀ v₁)
        (hx : (lift (𝟙 _) (SSet.const x) ≫ T) ≫ toAlgebra (associativeMonoidal E.proj) g ≫ p =
          toAlgebra qB f ≫ p), ∃ h,
        (actionIso hg hp (F.map _ hx hTx.2)).hom ≫
            eqToHom h ▷ _ ≫ _ ◁ (ω v₀).hom =
          (ω v₁).hom ≫ (actionIso hg hp (F.map ψ (marked_comp hψ) hψc)).hom ▷
            (assocColours E).obj (HomotopyCategory.mk x) ≫ (α_ _ _ _).hom := by
  have hobj : ∀ v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌,
      hTx.underlying.app _ v = valueAt hT v x := fun v =>
    Subtype.ext (lift_const_app_vertex v.1 x)
  let ω := fun v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌ =>
    eqToIso (congrArg (fun z => (markedColours hg.1).obj (HomotopyCategory.mk z)) (hobj v)) ≪≫
      valueIso O hψ hT hg v x
  refine ⟨ω, fun {v v'} e => ?_, fun v =>
    ⟨congrArg (fun z => (markedColours hg.1).obj (HomotopyCategory.mk z)) (hobj v), rfl⟩,
    fun {y v₀ v₁} F hx => ?_⟩
  · have hee : (e.map hTx.underlying).edge = ((zeroEdge e (Edge.id x)).map (valueMap hT)).edge :=
      Subtype.ext (lift_const_app_edge e.edge.1 x)
    obtain ⟨_, _, he⟩ := map_homMk_of_edge_eq (markedColours hg.1) (e.map hTx.underlying)
      ((zeroEdge e (Edge.id x)).map (valueMap hT)) hee
    have hn := valueIso_natural O hψ hT hg e (Edge.id x)
    have hid : (assocColours E).map (HomotopyCategory.homMk (Edge.id x).toTruncated) = 𝟙 _ :=
      (congrArg (assocColours E).map (HomotopyCategory.homMk_id _)).trans
        ((assocColours E).map_id _)
    rw [hid, tensorHom_id] at hn
    have hk := congrArg (fun z => (markedColours hg.1).obj (HomotopyCategory.mk z)) (hobj v')
    exact (congrArg (fun z => z ≫ (ω v').hom) he).trans ((cancel_middle (k' := hk)).trans
      ((congrArg (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm))
  · have hTc : ∀ e, IsCoCartesianEdge (toAlgebra qB f ≫ p) e →
        IsCoCartesianEdge (toAlgebra (associativeMonoidal E.proj) g ≫ p)
          (T.app _ (show (Domain qB f E) _⦋1⦌ from (e, (Edge.id x).edge))) := fun e he =>
      lift_const_app_edge (T := T) e x ▸ hTx.2 e he
    obtain ⟨_, _, _, hc⟩ := actionIso_congr hg hp (F.map _ hx hTx.2) (valueFaces hT x hTc F)
      (lift_const_app_edge F.face₀.edge x) (lift_const_app_edge F.face₁.edge x)
    obtain ⟨_, hf⟩ := valueIso_face O hψ hT hg (K := x) hp hTc hψc F
    exact ⟨_, face_transport hc hf⟩

end transformFamily.Operations

end InfinityCat
