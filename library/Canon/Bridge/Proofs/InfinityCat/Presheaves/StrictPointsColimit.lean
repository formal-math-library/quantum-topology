import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsTriangle
import Canon.Bridge.Proofs.InfinityCat.Presheaves.TotalSpaceColimit
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Colimits of diagrams of discrete spaces by their elements

Let a functor `G` from a category `A` to Kan complexes be weakly equivalent to a functor of sets
`H`, by a natural map `β`. A labelling of a shape `L` by chains of `A` with apex `T` gives a
colimit cocone in spaces as soon as the composite points, from the simplices of `L` with an
element over their chain to `T`, are a weak equivalence.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6.

## Main results

* `InfinityCat.DiscretePoints.isColimitCylinder_toStrictCocone`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.DiscretePoints

variable {A : Type} [Category.{u} A] {H : A ⥤ Type u}
  {G : A ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
  (β : H ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ G ⋙ ObjectProperty.ι _)
  {L : SSet.{u}} {T : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
  (Q : PointsLabelling G T L) (l : L _⦋0⦌)

/-- The object over a vertex. -/
abbrev baseObj : A :=
  (Q.chain l).obj 0

/-- A simplex of the fibre over a vertex lies over a degeneracy of the vertex. -/
theorem fibre_proj {d : SimplexCategoryᵒᵖ}
    (w : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}).obj d) :
    L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op l = w.1.down.1.1 := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 w.2
  exact (congrArg (fun g => L.map (Quiver.Hom.op g) l) (Subsingleton.elim _ f)).trans
    (congrArg ULift.down hf)

/-- The chain of elements of a simplex of the fibre is constant over the base object. -/
theorem fibre_chain {d : SimplexCategoryᵒᵖ}
    (w : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}).obj d) {i j : Fin (d.unop.len + 1)}
    (h : i ≤ j) :
    (⟨_, _, (w.1.down.1.2.map (homOfLE h)).val⟩ : Σ X Y : A, X ⟶ Y) =
      ⟨baseObj Q l, baseObj Q l, 𝟙 _⟩ := by
  have e : w.1.down.1.2 ⋙ CategoryOfElements.π H =
      (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙ Q.chain l :=
    w.1.down.2.trans ((congrArg Q.chain (fibre_proj Q l w).symm).trans (Q.chain_map _ l))
  refine (congrArg (fun F : ComposableArrows A _ =>
    (⟨_, _, F.map (homOfLE h)⟩ : Σ X Y : A, X ⟶ Y)) e).trans ?_
  have key : ∀ (a b : Fin 1) (f : a ⟶ b), (⟨_, _, (Q.chain l).map f⟩ : Σ X Y : A, X ⟶ Y) =
      ⟨baseObj Q l, baseObj Q l, 𝟙 _⟩ := by
    intro a b f
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact congrArg (fun g => (⟨_, _, g⟩ : Σ X Y : A, X ⟶ Y)) ((Q.chain l).map_id 0)
  exact key _ _ _

theorem fibre_obj {d : SimplexCategoryᵒᵖ}
    (w : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}).obj d) (i : Fin (d.unop.len + 1)) :
    (w.1.down.1.2.obj i).1 = baseObj Q l :=
  congrArg Sigma.fst (fibre_chain Q l w (le_refl i))

/-- The element of a simplex of the fibre at a vertex. -/
def fibreElement {d : SimplexCategoryᵒᵖ}
    (w : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}).obj d) (i : Fin (d.unop.len + 1)) :
    H.obj (baseObj Q l) :=
  H.map (eqToHom (fibre_obj Q l w i)) (w.1.down.1.2.obj i).2

/-- The element is the same at all vertices. -/
theorem fibreElement_eq {d : SimplexCategoryᵒᵖ}
    (w : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}).obj d) (i : Fin (d.unop.len + 1)) :
    fibreElement Q l w i = fibreElement Q l w 0 := by
  have key : ∀ {X Y B : A} (g : X ⟶ Y) (eX : X = B) (eY : Y = B),
      (⟨X, Y, g⟩ : Σ X Y : A, X ⟶ Y) = ⟨B, B, 𝟙 B⟩ → g ≫ eqToHom eY = eqToHom eX := by
    intro X Y B g eX eY hg
    cases hg
    exact Category.id_comp _
  unfold fibreElement
  rw [← (w.1.down.1.2.map (homOfLE (Fin.zero_le i))).2, ← Functor.map_comp_apply]
  exact congrArg (fun g => H.map g (w.1.down.1.2.obj 0).2)
    (key _ _ _ (fibre_chain Q l w (Fin.zero_le i)))

/-- The simplices of the fibre are the elements over the base object. -/
def fibreToElements : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj ((Functor.const _).obj (H.obj (baseObj Q l))) where
  app d := ↾fun w => ULift.up (fibreElement Q l w 0)
  naturality d d' θ := by
    ext w
    apply ULift.ext
    exact fibreElement_eq Q l w (θ.unop.toOrderHom 0)

theorem isIso_fibreToElements : IsIso (fibreToElements (H := H) Q l) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun w w' h => ?_, fun h => ?_⟩
  · have key : ∀ (el el' : H.Elements) (e : el.1 = baseObj Q l) (e' : el'.1 = baseObj Q l),
        H.map (eqToHom e) el.2 = H.map (eqToHom e') el'.2 → el = el' := by
      rintro ⟨X, a⟩ ⟨X', a'⟩ (rfl : X = _) (rfl : X' = _) ha
      simp only [eqToHom_refl, Functor.map_id_apply] at ha
      rw [ha]
    have hσ : w.1.down.1.1 = w'.1.down.1.1 := (fibre_proj Q l w).symm.trans (fibre_proj Q l w')
    refine Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext hσ (PointsLabelling.elementsChain_ext _ _
      (w.1.down.2.trans ((congrArg Q.chain hσ).trans w'.1.down.2.symm)) ?_))))
    exact key _ _ (fibre_obj Q l w 0) (fibre_obj Q l w' 0) (congrArg ULift.down h)
  · obtain ⟨h⟩ := h
    obtain ⟨⟨n⟩⟩ := d
    let x : (Q.elements H) _⦋0⦌ := ⟨(l, ComposableArrows.mk₀ ⟨baseObj Q l, h⟩),
      ComposableArrows.ext₀ rfl⟩
    have hx : (Q.elementsProj H).app _ x =
        InfinityCat.vertexOf (L.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op l) 0 := by
      refine Eq.trans ?_ (Functor.map_comp_apply L _ _ l)
      exact ((congrArg (fun g => L.map (Quiver.Hom.op g) l)
        (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
          (𝟙 ⦋0⦌))).trans (Functor.map_id_apply L _ l)).symm
    obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := Q.isDiscreteLeftFibration_elementsProj H n _ x hx
    refine ⟨⟨⟨y⟩, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ULift.ext _ _ hy.symm⟩⟩,
      ULift.ext _ _ ?_⟩
    have hel : y.1.2.obj 0 = (⟨baseObj Q l, h⟩ : H.Elements) :=
      congrArg (fun w : (Q.elements H) _⦋0⦌ => w.1.2.obj 0) hy₀
    have key : ∀ (el : H.Elements) (e : el.1 = baseObj Q l),
        el = (⟨baseObj Q l, h⟩ : H.Elements) → H.map (eqToHom e) el.2 = h := by
      rintro _ e rfl
      simp
    exact key _ _ hel

/-- The points of the fibre. -/
def fibrePoints : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩ : SSet.{u + 1}) ⟶
    liftedHom ptKan.{u} (G.obj (baseObj Q l)) where
  app d := ↾fun w => ULift.up (constSimplex (pointHom β (fibreElement Q l w 0)) d)
  naturality d d' θ := by
    ext w
    apply ULift.ext
    refine Eq.trans ?_ (map_constSimplex _ θ).symm
    exact congrArg (fun a => constSimplex (pointHom β a) d')
      (fibreElement_eq Q l w (θ.unop.toOrderHom 0))

/-- The points of the fibre are a weak equivalence if the values are discrete. -/
theorem isWeakEquivalence_fibrePoints (hβ : Canon.IsWeakEquivalence (β.app (baseObj Q l))) :
    Canon.IsWeakEquivalence (fibrePoints β Q l) := by
  let _ : ∀ c, Unique (ptKan.{u}.obj.obj c) := fun _ => SSet.stdSimplex.objEquiv.unique
  let e := SSet.pointsIso ptKan.{u}.obj (G.obj (baseObj Q l)).obj
  have hu : Canon.IsWeakEquivalence
      (SSet.uliftFunctor.{u + 1, u}.map (β.app (baseObj Q l) ≫ e.inv)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
        ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hβ.comp (.of_isIso _))))))
  have := isIso_fibreToElements (H := H) Q l
  have heq : fibreToElements Q l ≫
      SSet.uliftFunctor.{u + 1, u}.map (β.app (baseObj Q l) ≫ e.inv) = fibrePoints β Q l := by
    ext d w
    apply ULift.ext
    refine Functor.functorHom_ext fun c θ => ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact (NatTrans.naturality_apply (β.app (baseObj Q l)) θ (fibreElement Q l w 0)).symm
  exact heq ▸ (Canon.IsWeakEquivalence.of_isIso (fibreToElements Q l)).comp hu

/-- The points on the fibre form a family. -/
theorem comp_pointsCylinder_eq :
    ((fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨l⟩).ι ▷ Δ[1] ≫ pointsCylinder β Q) ≫ ofNerve _ =
      BottomAction.nerveMap (fst _ Δ[1] ≫ fibrePoints β Q l)
        (KanExtensions.isConstantAtZero_const (G.obj (baseObj Q l)) (snd _ Δ[1])) := by
  refine comp_ofNerve_eq_bottomAction _ _ ?_ ?_ fun {d} x i j h hi hj d' θ => ?_
  · exact (ι₀_comp_assoc _ _).trans
      ((congrArg (_ ≫ ·) (ι₀_pointsCylinder β Q)).trans (comp_const _ _))
  · ext d w
    refine eq_const_of_forall_map _ fun i j h => ?_
    refine Eq.trans (b := (⟨_, _, G.map (w.1.down.1.2.map (homOfLE h)).val⟩ :
        Σ P R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y, P ⟶ R))
      (congrArg (fun g => (⟨_, _, g⟩ :
        Σ P R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y, P ⟶ R))
          (Category.id_comp _)) ?_
    exact (congrArg (fun m : Σ X Y : A, X ⟶ Y => (⟨_, _, G.map m.2.2⟩ :
      Σ P R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y, P ⟶ R))
        (fibre_chain Q l w h)).trans (congrArg (fun g => (⟨_, _, g⟩ :
          Σ P R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y, P ⟶ R))
            (G.map_id _))
  · have key : ∀ (p p' : Fin 2 × H.Elements) (m : p ⟶ p') (B : A) (e : p'.2.1 = B),
        p.1 = 0 → p'.1 = 1 →
          (⟨_, _, (spanFunctor β).map m⟩ : Σ P R : ObjectProperty.FullSubcategory
            fun Y : SSet.{u} => KanComplex Y, P ⟶ R) =
          ⟨ptKan.{u}, G.obj B, pointHom β (H.map (eqToHom e) p'.2.2)⟩ := by
      rintro ⟨ε, el⟩ ⟨ε', el'⟩ m B e h₀ h₁
      obtain rfl : ε = 0 := h₀
      obtain rfl : ε' = 1 := h₁
      subst e
      refine congrArg (fun g => (⟨ptKan.{u}, G.obj el'.1, g⟩ : Σ P R :
        ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y, P ⟶ R)) ?_
      refine (pointHom_map β m.2.val el.2).trans (congrArg (pointHom β) ?_)
      exact m.2.2.trans (Functor.map_id_apply H _ _).symm
    refine ⟨pointHom β (fibreElement Q l x.1 j), ?_, key _ _ _ _ (fibre_obj Q l x.1 j) hi hj⟩
    exact congrArg (fun a => constSimplex (pointHom β a) d')
      ((fibreElement_eq Q l x.1 _).trans (fibreElement_eq Q l x.1 j).symm)

/-- The vertices of the cocone over `0`. -/
theorem ι₀_cylinder_app (v : L _⦋0⦌) :
    (ι₀ ≫ Q.toStrictCocone.cylinder).app _ ⟨v⟩ = CoherentNerve.vertexOf (G.obj (baseObj Q v)) :=
  have h : Q.chain v ⋙ G = ComposableArrows.mk₀ (G.obj (baseObj Q v)) := ComposableArrows.ext₀ rfl
  have h' : Q.diagram.app (op ⦋0⦌) ⟨v⟩ = CoherentNerve.vertexOf (G.obj (baseObj Q v)) :=
    congrArg (fun F : ComposableArrows (ObjectProperty.FullSubcategory fun Y : SSet.{u} =>
      KanComplex Y) 0 => (ofNerve _).app (op ⦋0⦌) F) h
  Eq.trans (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ kanComplexNerve.{u} =>
    φ.app (op ⦋0⦌) ⟨v⟩) Q.toStrictCocone.ι₀_cylinder) h'

/-- The points start at the point of the spaces. -/
theorem ι₀_comp_pointsCylinder :
    ι₀ ≫ pointsCylinder β Q ≫ ofNerve _ = SSet.const kanComplexNerve.point.{u} :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofNerve _) (ι₀_pointsCylinder β Q)).trans
    ((const_comp _ _).trans (congrArg SSet.const (KanNerveConstColimit.eq_vertexOf _).symm)))

/-- The first two faces of a triangle meet. -/
theorem ι₁_whiskerLeft_δ (Z : SSet.{u + 1}) :
    ι₁ ≫ (Z ◁ SSet.stdSimplex.δ 2) =
      ι₀ ≫ (Z ◁ (SSet.stdSimplex.δ 0 : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_fst]
    exact (ι₁_fst Z).trans (ι₀_fst Z).symm
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
    ext ⟨⟨d⟩⟩ z
    refine congrArg Fin.val ?_
    exact (show (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Fin 2) =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom (0 : Fin 2) by decide)

/-- The points end at the diagram. -/
theorem ι₁_comp_pointsCylinder :
    ι₁ ≫ pointsCylinder β Q ≫ ofNerve _ =
      SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H) ≫ ι₀ ≫ Q.toStrictCocone.cylinder :=
  (congrArg (ι₁ ≫ ·) (face_two_triangle β Q).symm).trans
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ triangle β Q) (ι₁_whiskerLeft_δ (SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H))))).trans
        ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (face_zero_triangle β Q)).trans
          (ι₀_comp_assoc _ _))))

/-- Every fibre gives the points of the value at its vertex. -/
theorem exists_family_fibre (hβ : ∀ b, Canon.IsWeakEquivalence (β.app b)) (v : L _⦋0⦌)
    (z : kanComplexNerve.{u} _⦋0⦌) (hz : CoherentNerve.vertexOf (G.obj (baseObj Q v)) = z) :
    ∃ θ : (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨v⟩ : SSet.{u + 1}) ⟶
        SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point z,
      MapSpace.family θ =
          (fibre (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H)) ⟨v⟩).ι ▷ Δ[1] ≫ pointsCylinder β Q ≫ ofNerve _ ∧
        HigherCat.IsWeakEquivalence θ := by
  subst hz
  rw [KanNerveConstColimit.eq_vertexOf kanComplexNerve.point.{u}]
  obtain ⟨θ, hθ, hθw⟩ := KanExtensions.exists_family_eq_bottomAction (fibrePoints β Q v)
    (isWeakEquivalence_fibrePoints β Q v (hβ _))
  exact ⟨θ, hθ.trans ((comp_pointsCylinder_eq β Q v).symm.trans (Category.assoc _ _ _)),
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 hθw⟩

/-- **The strict cocone of a labelled shape of discrete spaces is a colimit if its elements give
the points of the apex.** -/
theorem isColimitCylinder_toStrictCocone (hβ : ∀ b, Canon.IsWeakEquivalence (β.app b))
    (hQ : Canon.IsWeakEquivalence (elementsPoints β Q)) :
    IsColimitCylinder Q.toStrictCocone.cylinder
      (CoherentNerve.vertexOf T) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨θ, hθ, hθw⟩ := KanExtensions.exists_family_eq_bottomAction (elementsPoints β Q) hQ
  revert θ
  rw [← KanNerveConstColimit.eq_vertexOf kanComplexNerve.point.{u}]
  intro θ hθ hθw
  refine isColimitCylinder_of_totalSpace
    (Q.isDiscreteLeftFibration_elementsProj H).uliftFunctor_map.leftFibrations
    Q.toStrictCocone.ι₁_cylinder
    (ι₀_comp_pointsCylinder β Q) (ι₁_comp_pointsCylinder β Q)
    (fun v => exists_family_fibre β Q hβ v.down _ (ι₀_cylinder_app Q v.down).symm) θ
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hθw) ?_
  exact (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨triangle β Q, face_two_triangle β Q, face_zero_triangle β Q,
      (face_one_triangle β Q).trans hθ.symm⟩

end InfinityCat.DiscretePoints

end
