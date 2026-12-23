/-
The assembled coherent data on the families with the property.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Assemble

/-!
# The restriction of the assembled data

When the values at the families with the property are those of the given data, the assembled
data agree with them there, on the nose.

* `FamPseudoOn.step_hom_taut`, `FamPseudoOn.valuesTri_taut`: morphisms and triangles.
* `FamPseudoOn.assemble_toMap`: the maps on simplicial sets of families with the property.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve DiskFunctor DiskFunctor.LinearStructure

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop}

/-- Triangles with equal sides and corresponding cells are equal. -/
theorem Tri.ext_cell {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {a : h ⟶ f ≫ g} {b : h' ⟶ f' ≫ g'} (hf : f = f') (hg : g = g') (hh : h = h')
    (hab : a = eqToHom hh ≫ b ≫ eqToHom (by rw [hf, hg])) :
    (⟨X, Y, Z, f, g, h, a⟩ : Tri k) = ⟨X, Y, Z, f', g', h', b⟩ := by
  subst hf hg hh
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hab
  subst hab
  rfl

namespace FamPseudoOn

variable {V : FamPseudoOn k Q P} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)

/-- The values of the data at a family with the property. -/
abbrev tautIndex {D : Q.In P} (hD : ∀ i, ¬ Large (D.1.fam.2 i)) : PickIndex V Large :=
  ⟨D.1, _, Pick.taut V Large D hD⟩

variable {D D' D'' : Q.In P} (hD : ∀ i, ¬ Large (D.1.fam.2 i))
  (hD' : ∀ i, ¬ Large (D'.1.fam.2 i)) (hD'' : ∀ i, ¬ Large (D''.1.fam.2 i))

theorem step_out (j : PickIndex V Large) (f : D.1 ⟶ j.1) :
    ∃ e : PrOp.Fam.Hom.functor (step hL (i := tautIndex (V := V) hD) (j := j) f).hom =
        j.2.2.col.cocone.leg D f,
      ∀ (X : Q.In P) (d : X.1 ⟶ D.1) (x : (V.obj X).total),
        ((step hL (i := tautIndex (V := V) hD) (j := j) f).iso.hom.hom.app X d).app x =
          eqToHom (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
            Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) e) ≫
            (j.2.2.col.cocone.cell d f (d ≫ f) rfl).inv.app x := by
  by_cases h : ∃ e : tautIndex (V := V) hD = j, f = eqToHom (congrArg Sigma.fst e)
  · obtain ⟨e₀, he₀⟩ := h
    subst e₀
    obtain rfl : f = 𝟙 D.1 := he₀.trans (eqToHom_refl _ _)
    have hF := V.isStrictId_diskFunctor
    rw [step_id]
    refine ⟨(hF.map_id D).symm, fun X d x => ?_⟩
    refine ((Category.id_comp _).trans (eqToHom_app
      (congrArg ((V.diskFunctor.tautCocone D).cocone.leg X) (Category.comp_id d).symm) x)).trans ?_
    exact eqToHom_eq_comp_inv ((V.diskFunctor.mapComp d (𝟙 D.1) (d ≫ 𝟙 D.1) rfl).app x) _ _
      (by rw [hF.map_id, Category.comp_id]; rfl)
      (hF.mapComp_id_app d _ rfl x (by rw [hF.map_id, Category.comp_id]; rfl))
  · rw [step, dif_neg h]
    have hs := (hasMultiLegs_precomp (i := tautIndex (V := V) hD) (j := j) f D (𝟙 D.1))
    refine ⟨hs.choose_spec.2.trans (congrArg (j.2.2.col.cocone.leg D) (Category.id_comp f)),
      fun X d x => ?_⟩
    refine Eq.trans (congrArg (· ≫ _) (eqToHom_app_postcomp hs.choose_spec.2 X d x)) ?_
    refine (congrArg (_ ≫ ·)
      (j.2.2.col.cocone.cell_inv_congr d (Category.id_comp f) _ rfl x)).trans ?_
    exact eqToHom_trans_assoc _ _ _
where
  eqToHom_app_postcomp {M : Q.Wide} {Y Z : PrOp.Fam.{w} k}
      {G : V.diskFunctor.PathCocone M Y.total} {Φ Ψ : Y.total ⥤ Z.total} (e : Φ = Ψ) (X : Q.In P)
      (d : X.1 ⟶ M) (x : (V.obj X).total) :
      ((eqToIso (congrArg G.postcomp e)).hom.hom.app X d).app x =
        eqToHom (congrArg (fun Φ : Y.total ⥤ Z.total => Φ.obj ((G.cocone.leg X d).obj x)) e) := by
    subst e
    rfl

/-- Out of a family with the property the functor of a morphism is the leg at it. -/
theorem fn_out (j : PickIndex V Large) (f : D.1 ⟶ j.1) :
    (extensionData hL).fn (i := tautIndex (V := V) hD) (j := j) f = j.2.2.col.cocone.leg D f :=
  (step_out hL hD j f).1

theorem fillerApp_out (j : PickIndex V Large) (f : D.1 ⟶ j.1) (X : Q.In P) (d : X.1 ⟶ D.1)
    (x : (V.obj X).total) :
    ((extensionData hL).fillerApp (i := tautIndex (V := V) hD) (j := j) f X d x).hom =
      eqToHom (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
          Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD j f)) ≫
        (j.2.2.col.cocone.cell d f (d ≫ f) rfl).inv.app x :=
  (step_out hL hD j f).2 X d x

theorem fillerApp_out_inv (j : PickIndex V Large) (f : D.1 ⟶ j.1) (X : Q.In P) (d : X.1 ⟶ D.1)
    (x : (V.obj X).total) :
    ((extensionData hL).fillerApp (i := tautIndex (V := V) hD) (j := j) f X d x).inv =
      (j.2.2.col.cocone.cell d f (d ≫ f) rfl).hom.app x ≫
        eqToHom (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
          Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD j f)).symm :=
  inv_eq_comp_eqToHom _ ((j.2.2.col.cocone.cell d f (d ≫ f) rfl).app x) _
    (fillerApp_out hL hD j f X d x)

/-- The isomorphism of a path out of a family with the property is the action of the path. -/
theorem pathMap_out (j : PickIndex V Large) {f g : D.1 ⟶ j.1} (γ : Path f g) :
    ((extensionData hL).pathMap (i := tautIndex (V := V) hD) (j := j) γ).hom =
      eqToHom (fn_out hL hD j f) ≫ j.2.2.col.action.move D γ ≫
          eqToHom (fn_out hL hD j g).symm := by
  let θ : (extensionData hL).fn (i := tautIndex (V := V) hD) (j := j) f ≅
      (extensionData hL).fn (i := tautIndex (V := V) hD) (j := j) g :=
    eqToIso (fn_out hL hD j f) ≪≫ j.2.2.col.moveIso D γ ≪≫
      eqToIso (fn_out hL hD j g).symm
  refine (congrArg Iso.hom ((extensionData hL).eq_pathMap (i := tautIndex (V := V) hD)
    (j := j) γ (θ := θ) fun X d x => ?_)).symm
  refine Eq.trans ?_ (path_square ((j.2.2.col.cocone.cell d f (d ≫ f) rfl).app x)
    ((j.2.2.col.cocone.cell d g (d ≫ g) rfl).app x)
    (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
      Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD j f))
    (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
      Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD j g))
    (fillerApp_out hL hD j f X d x) (fillerApp_out_inv hL hD j g X d x)
    (γ := (j.2.2.col.action.move D γ).app (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) ?_)
  · exact congrArg₂ (· ≫ ·) (eqToHom_app (fn_out hL hD j f) _)
      (congrArg (_ ≫ ·) (eqToHom_app (fn_out hL hD j g).symm _))
  · have h := NatTrans.congr_app (j.2.2.col.action.move_precomp d γ
      (h := d ≫ f) (h' := d ≫ g) rfl rfl) x
    rw [SliceCocone.push_app] at h
    refine (congrArg (· ≫ _) h).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (((j.2.2.col.action.move D γ).app (((V.diskFunctor.map X D).obj ⟨d⟩).obj x)) ≫ ·)
        ((j.2.2.col.cocone.cell d g (d ≫ g) rfl).inv_hom_id_app x)).trans (Category.comp_id _))

/-- The comparison of a composite with a morphism between families with the property is the
comparison of the cocone. -/
theorem mapComp_out (j : PickIndex V Large) (f : D.1 ⟶ D'.1) (g : D'.1 ⟶ j.1)
    (h : D.1 ⟶ j.1) (e : f ≫ g = h) :
    ((extensionData hL).mapComp (i := tautIndex (V := V) hD) (j := tautIndex hD')
        (l := j) f g h e).hom =
      eqToHom (fn_out hL hD j h) ≫ (j.2.2.col.cocone.cell f g h e).hom ≫
        eqToHom (congrArg₂ (· ⋙ ·) (fn_out hL hD (tautIndex (V := V) hD') f)
          (fn_out hL hD' j g)).symm := by
  let θ : (extensionData hL).fn (i := tautIndex (V := V) hD) (j := j) h ≅
      (extensionData hL).fn (i := tautIndex (V := V) hD) (j := tautIndex hD') f ⋙
        (extensionData hL).fn (i := tautIndex (V := V) hD') (j := j) g :=
    eqToIso (fn_out hL hD j h) ≪≫ j.2.2.col.cocone.cell f g h e ≪≫
      eqToIso (congrArg₂ (· ⋙ ·) (fn_out hL hD (tautIndex (V := V) hD') f)
        (fn_out hL hD' j g)).symm
  refine (congrArg Iso.hom ((extensionData hL).eq_mapComp (i := tautIndex (V := V) hD)
    (j := tautIndex hD') (l := j) f g h e (θ := θ) fun X d x => ?_)).symm
  have hassoc : (d ≫ f) ≫ g = d ≫ h := (Category.assoc d f g).trans (congrArg (d ≫ ·) e)
  refine Eq.trans ?_ (comp_square
    (congrArg (fun Φ : (V.obj D).total ⥤ (PickIndex.fam j).total =>
        Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x))
      (congrArg₂ (· ⋙ ·) (fn_out hL hD (tautIndex (V := V) hD') f)
        (fn_out hL hD' j g)).symm)
    ((j.2.2.col.cocone.cell d h (d ≫ h) rfl).app x)
    (congrArg (fun a => (j.2.2.col.cocone.leg X a).obj x) hassoc.symm)
    (congrArg (fun a => (j.2.2.col.cocone.leg X a).obj x) hassoc)
    (congrArg (fun Φ : (V.obj D').total ⥤ (PickIndex.fam j).total =>
      Φ.obj (((V.diskFunctor.map X D').obj ⟨d ≫ f⟩).obj x)) (fn_out hL hD' j g)).symm
    (fillerApp_out hL hD j h X d x)
    (fillerApp_out_inv hL hD' j g X (d ≫ f) x)
    (eqToHom_comp_map (fn_out hL hD' j g)
      (congrArg (fun Φ : (V.obj D).total ⥤ (V.obj D').total =>
          Φ.obj (((V.diskFunctor.map X D).obj ⟨d⟩).obj x))
        (fn_out hL hD (tautIndex (V := V) hD') f)).symm
      (fillerApp_out_inv hL hD (tautIndex (V := V) hD') f X d x) _ _)
    (j.2.2.col.cocone.cell_hom_congr (w' := hassoc) hassoc x)
    (j.2.2.col.cocone.cell_comp d f (d ≫ f) g h (d ≫ h) rfl e rfl hassoc x).symm)
  exact congrArg₂ (· ≫ ·) (eqToHom_app (fn_out hL hD j h) _)
    (congrArg (_ ≫ ·) (eqToHom_app
      (congrArg₂ (· ⋙ ·) (fn_out hL hD (tautIndex (V := V) hD') f)
        (fn_out hL hD' j g)).symm _))

/-- Between families with the property the morphisms of values are those of the data. -/
theorem step_hom_taut (f : D.1 ⟶ D'.1) :
    (step hL (i := tautIndex (V := V) hD) (j := tautIndex hD') f).hom = (V.val D D').obj ⟨f⟩ :=
  PrOp.Fam.Hom.ext' ((Factor.index_hom _).trans (V.index_val f).symm)
    (fn_out hL hD (tautIndex (V := V) hD') f)

/-- The triangle of three values and a class of paths. -/
def valuesTri (i j l : PickIndex V Large) {f : i.1 ⟶ j.1} {g : j.1 ⟶ l.1} {h : i.1 ⟶ l.1}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : Tri k :=
  ⟨_, _, _, (step hL f).hom, (step hL g).hom, (step hL h).hom,
    cellOf ((extensionData hL).classMap c ≪≫ (extensionData hL).mapComp f g (f ≫ g) rfl)
      ((index_hom_eq_of_class hL c).trans ((step hL (f ≫ g)).index_hom.trans (funext fun a =>
        (OperadicNerve.Fam.Hom.index_comp f.1 g.1 a).trans ((congrArg₂ Option.bind
          (congrFun (step hL f).index_hom a).symm (step hL g).index_hom.symm).trans
            (PrOp.Fam.Hom.index_comp (step hL f).hom (step hL g).hom a).symm))))⟩

/-- Between families with the property the triangles of values are those of the data. -/
theorem valuesTri_taut {f : D.1 ⟶ D'.1} {g : D'.1 ⟶ D''.1} {h : D.1 ⟶ D''.1}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    valuesTri hL (tautIndex (V := V) hD) (tautIndex hD') (tautIndex hD'') c =
      ⟨_, _, _, (V.val D D').obj ⟨f⟩, (V.val D' D'').obj ⟨g⟩, (V.val D D'').obj ⟨h⟩,
        V.triangleCell c⟩ := by
  refine Tri.ext_cell (step_hom_taut hL hD hD' f) (step_hom_taut hL hD' hD'' g)
    (step_hom_taut hL hD hD'' h) (cell_ext fun x => ?_)
  induction c using Quotient.ind with | _ γ =>
  have h₁ := NatTrans.congr_app (pathMap_out hL hD (tautIndex (V := V) hD'') γ) x
  have h₂ := NatTrans.congr_app
    (mapComp_out hL hD hD' (tautIndex (V := V) hD'') f g (f ≫ g) rfl) x
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  exact conj_cells x (fn_out hL hD (tautIndex (V := V) hD'') h)
    (fn_out hL hD (tautIndex (V := V) hD'') (f ≫ g))
    (congrArg₂ (· ⋙ ·) (fn_out hL hD (tautIndex (V := V) hD') f)
      (fn_out hL hD' (tautIndex (V := V) hD'') g))
    (k' := (V.comp f g).1.hom.app x) (Category.id_comp _)
    (cellApp_eqToHom _ x) (cellApp_eqToHom _ x)
where
  conj_cells {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (x : A)
      {F₀ F₁ F₂ G₀ G₁ G₂ : A ⥤ B} {m : F₁ ⟶ G₁} {k : G₁ ⟶ G₂} (p : F₀ = F₁) (q : F₂ = G₁)
      (r : G₀ = G₂) {k' : G₁.obj x ⟶ G₂.obj x} (hk : k.app x = k')
      {u : F₀.obj x ⟶ F₁.obj x} {v : G₂.obj x ⟶ G₀.obj x}
      (hu : u = eqToHom (congrArg (fun T => T.obj x) p))
      (hv : v = eqToHom (congrArg (fun T => T.obj x) r.symm)) :
      (eqToHom p ≫ m ≫ eqToHom q.symm).app x ≫ (eqToHom q ≫ k ≫ eqToHom r.symm).app x =
        u ≫ (m.app x ≫ k') ≫ v := by
    subst p q r hk hu hv
    simp

variable (value : C → Pr.{w, w, w+1} k)
  (pick : ∀ X : Q.Wide, V.Pick Large X fun l => value (X.fam.2 l))
  (hP : ∀ {M : C}, P M → ¬ Large M)
  (hpick : ∀ D : Q.In P, pickIndex value pick D.1 = tautIndex (V := V) fun i => hP (D.2 i))

include hpick in
/-- Where all families have the property the assembled data give the map of the given ones. -/
theorem assemble_toMap {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      P ((OperadicNerve.family (j.app _ v)).2 l))
    (hjE : ∀ e : K _⦋1⦌, Q.mem ((CoherentNerve.underlying (j.app _ e)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))) :
    (assemble hL value pick).toMap j (fun _ _ => trivial) hjE = V.toMap j hj hjE := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri fun a b c hab hbc => ?_)
  let E (i : ULift.{w + 1} (Fin (d.unop.len + 1))) : Q.In P :=
    FamPseudoOn.vertexFam (Q := Q) (j.app _ σ) (FamPseudo.mem_simplex j hj σ) i
  refine Eq.trans (b := valuesTri hL (pickIndex value pick (E a).1) (pickIndex value pick (E b).1)
    (pickIndex value pick (E c).1) (FamPseudoOn.triangleClass (j.app _ σ)
      (FamPseudo.mem_simplex j hj σ) (mem_edge_simplex j hjE σ) hab hbc)) rfl ?_
  have key : ∀ (p q r : PickIndex V Large) (hp : p = tautIndex (V := V) fun i => hP ((E a).2 i))
      (hq : q = tautIndex (V := V) fun i => hP ((E b).2 i))
      (hr : r = tautIndex (V := V) fun i => hP ((E c).2 i))
      {f : p.1 ⟶ q.1} {g : q.1 ⟶ r.1} {h : p.1 ⟶ r.1} (t : Path.Homotopic.Quotient h (f ≫ g))
      {f' : (E a).1 ⟶ (E b).1} {g' : (E b).1 ⟶ (E c).1} {h' : (E a).1 ⟶ (E c).1}
      (t' : Path.Homotopic.Quotient h' (f' ≫ g')), HEq f f' → HEq g g' → HEq h h' → HEq t t' →
      valuesTri hL p q r t = ⟨_, _, _, (V.val _ _).obj ⟨f'⟩, (V.val _ _).obj ⟨g'⟩,
        (V.val _ _).obj ⟨h'⟩, V.triangleCell t'⟩ := by
    rintro _ _ _ rfl rfl rfl f g h t f' g' h' t' hf hg hh ht
    obtain rfl := eq_of_heq hf
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq ht
    exact valuesTri_taut hL (D := E a) (D' := E b) (D'' := E c) _ _ _ t
  exact key _ _ _ (hpick _) (hpick _) (hpick _) _ _ HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end FamPseudoOn

end FactorizationHomology.Bridge

end
