/-
Universality of cocones on the part over an object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceLegs

/-!
# The universal cocone on the part over an object

* `SliceReading.Reads`: a cocone on the data reads as a cocone with an action of paths.
* `SliceReading.Reads.exists_hom`, `SliceReading.Reads.exists_iso`: their maps correspond.
* `SliceReading.readsOfHEqCocone`: a cocone with the legs and isomorphisms of a cocone with an
  action of paths reads as it.
* `SliceReading.readsOfHEq`, `SliceReading.isUniversal`: the cocone of a prescribed value reads
  as that of the value and is universal.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

/-- Two squares determine a third one. -/
theorem edge_square_cancel {A : Type*} [Category A] {a a' b b' c c' d d' : A} {u : a ⟶ a'}
    {p : a ⟶ b} {p' : a' ⟶ b'} {v : b ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {o : c ⟶ c'}
    {r : a ⟶ d} {r' : a' ⟶ d'} {z : d ⟶ d'} {s : d ⟶ c} {s' : d' ⟶ c'} (hq : Mono q')
    (h₀₂ : u ≫ r' = r ≫ z) (h₁₂ : v ≫ q' = q ≫ o) (hc : p ≫ q = r ≫ s) (hc' : p' ≫ q' = r' ≫ s')
    (hn : z ≫ s' = s ≫ o) : u ≫ p' = p ≫ v := by
  rw [← cancel_mono q', Category.assoc, Category.assoc, hc', h₁₂, reassoc_of% h₀₂, hn,
    reassoc_of% hc]

/-- A square conjugated by isomorphisms. -/
theorem edge_square_conj {A : Type*} [Category A] {a a' a₁ a₁' b b' b₁ b₁' : A} (rX : a ≅ a₁)
    (rY : b ≅ b₁) (rX' : a' ≅ a₁') (rY' : b' ≅ b₁') {c : a ⟶ b} {q : a₁ ⟶ b₁} {c' : a' ⟶ b'}
    {q' : a₁' ⟶ b₁'} (hc : c ≫ rY.hom = rX.hom ≫ q) (hc' : c' ≫ rY'.hom = rX'.hom ≫ q')
    {u : a ⟶ a'} {v : b ⟶ b'} (h : u ≫ c' = c ≫ v) :
    (rX.inv ≫ u ≫ rX'.hom) ≫ q' = q ≫ rY.inv ≫ v ≫ rY'.hom := by
  rw [Category.assoc, Category.assoc, ← hc', reassoc_of% h, Iso.inv_comp_eq, ← reassoc_of% hc,
    Iso.hom_inv_id_assoc]

/-- Two squares give the composite one. -/
theorem edge_square_trans {A : Type*} [Category A] {a a' b b' c c' d d' : A} {u : a ⟶ a'}
    {p : a ⟶ b} {p' : a' ⟶ b'} {v : b ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {o : c ⟶ c'}
    {r : a ⟶ d} {r' : a' ⟶ d'} {z : d ⟶ d'} {s : d ⟶ c} {s' : d' ⟶ c'} (hs : Mono s')
    (h₀₁ : u ≫ p' = p ≫ v) (h₁₂ : v ≫ q' = q ≫ o) (hc : p ≫ q = r ≫ s) (hc' : p' ≫ q' = r' ≫ s')
    (hn : z ≫ s' = s ≫ o) : u ≫ r' = r ≫ z := by
  rw [← cancel_mono s', Category.assoc, Category.assoc, ← hc', hn, ← reassoc_of% hc, ← h₁₂,
    reassoc_of% h₀₁]

variable {k : Type w} [CommRing k]

theorem isIso_cellApp {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) (x : X.total) :
    IsIso (cellApp a x) :=
  (inferInstance : IsIso (a.1.app x).hom)

namespace EdgeCocone

variable {K : SSet.{w + 2}} {D : CellMap k K} {E : PrOp.Fam.{w} k} (G G' : EdgeCocone D E)

/-- The isomorphism of a degenerate edge is a transport. -/
theorem cellApp_cell_id (a : K _⦋0⦌) (x : (D.obj a).total)
    (e : (Hom.functor (G.leg a)).obj x =
      (Hom.functor (D.map (SSet.Edge.id a) ≫ G.leg a)).obj x) :
    cellApp (G.cell (SSet.Edge.id a)) x = eqToHom e := by
  have hx : ∀ y, (Hom.functor (D.map (SSet.Edge.id a))).obj y = y := fun y => by
    rw [D.map_id]; rfl
  have h := G.cell_comp (SSet.Edge.CompStruct.idComp (SSet.Edge.id a)) x
  rw [D.cell_idComp, cellApp_eqToHom] at h
  have := isIso_cellApp (G.cell (SSet.Edge.id a)) x
  have h' := (cancel_epi (cellApp (G.cell (SSet.Edge.id a)) x)).1 h
  refine (app_of_eq (G.cell (SSet.Edge.id a)).1.hom (hx x).symm).trans ?_
  refine (congrArg (fun m => _ ≫ m ≫ _) (h'.trans (eqToHom_map _ _))).trans ?_
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

theorem app_comm_of_eq {G G' : EdgeCocone D E} {a b : K _⦋0⦌} (m : ∀ a, G.leg a ⟶ G'.leg a)
    {a' b' : K _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge a' b') (h : e.edge = e'.edge)
    (H : ∀ x, cellApp (m a) x ≫ cellApp (G'.cell e) x =
      cellApp (G.cell e) x ≫ cellApp (m b) ((Hom.functor (D.map e)).obj x)) (x : (D.obj a').total) :
    cellApp (m a') x ≫ cellApp (G'.cell e') x =
      cellApp (G.cell e') x ≫ cellApp (m b') ((Hom.functor (D.map e')).obj x) := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (K.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (K.δ 0) h).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  exact H x

/-- A family of isomorphisms commutes with the isomorphisms of all edges if it does with those
of edges that generate. -/
theorem comm_of_induction {S : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → Prop}
    (ind : ∀ T : K _⦋1⦌ → Prop, EdgeClosed T →
      (∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), S e → T e.edge) → ∀ e, T e)
    (m : ∀ a, G.leg a ⟶ G'.leg a)
    (hS : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), S e → ∀ x, cellApp (m a) x ≫ cellApp (G'.cell e) x =
      cellApp (G.cell e) x ≫ cellApp (m b) ((Hom.functor (D.map e)).obj x))
    {a b : K _⦋0⦌} (e : SSet.Edge a b) (x : (D.obj a).total) :
    cellApp (m a) x ≫ cellApp (G'.cell e) x =
      cellApp (G.cell e) x ≫ cellApp (m b) ((Hom.functor (D.map e)).obj x) := by
  refine ind (fun σ => ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), e.edge = σ → ∀ x,
    cellApp (m a) x ≫ cellApp (G'.cell e) x =
      cellApp (G.cell e) x ≫ cellApp (m b) ((Hom.functor (D.map e)).obj x)) ?_ ?_ _ e rfl x
  · have at' : ∀ (t : K _⦋2⦌) {i j : Fin 3} (h : i ≤ j) (l : Fin 3),
        SimplexCategory.mkOfLe i j h = SimplexCategory.δ l → (edgeAt t h).edge = K.δ l t :=
      fun t i j h l e => (map_op_congr t e).trans (by rw [SimplicialObject.δ_def])
    have h01 := fun t => at' t (show (0 : Fin 3) ≤ 1 by decide) 2
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)))
    have h12 := fun t => at' t (show (1 : Fin 3) ≤ 2 by decide) 0
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)))
    have h02 := fun t => at' t (show (0 : Fin 3) ≤ 2 by decide) 1
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)))
    refine ⟨fun v => fun {a b} e he x => ?_, fun t h₂ h₀ => fun {a b} e he x => ?_,
      fun t h₀ h₁ => fun {a b} e he x => ?_⟩
    · refine app_comm_of_eq m (SSet.Edge.id v) e (by rw [he]; rfl) (fun y => ?_) x
      rw [G.cellApp_cell_id v y (by rw [D.map_id, Category.id_comp]),
        G'.cellApp_cell_id v y (by rw [D.map_id, Category.id_comp])]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (app_of_eq (m v).1.hom
        (show (Hom.functor (D.map (SSet.Edge.id v))).obj y = y by rw [D.map_id]; rfl))).symm
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (eqToHom_trans _ _)).trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
          (Category.id_comp _)))).symm
    · refine app_comm_of_eq m (edgeAt t (show (0 : Fin 3) ≤ 2 by decide)) e
        ((h02 t).trans he.symm) (fun y => ?_) x
      let τ := triangleAt t (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
      have := isIso_cellApp (D.cell τ) y
      have hiso : IsIso ((Hom.functor (G'.leg (vertexAt t 2))).map (cellApp (D.cell τ) y)) :=
        Functor.map_isIso _ _
      exact edge_square_trans (@IsIso.mono_of_iso _ _ _ _ _ hiso) (h₂ _ (h01 t) y) (h₀ _ (h12 t) _)
        (G.cell_comp τ y) (G'.cell_comp τ y)
        (cellApp_naturality (m _) (cellApp (D.cell τ) y)).symm
    · refine app_comm_of_eq m (edgeAt t (show (0 : Fin 3) ≤ 1 by decide)) e
        ((h01 t).trans he.symm) (fun y => ?_) x
      let τ := triangleAt t (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
      have hiso := isIso_cellApp (G'.cell (edgeAt t (show (1 : Fin 3) ≤ 2 by decide)))
        ((Hom.functor (D.map (edgeAt t (show (0 : Fin 3) ≤ 1 by decide)))).obj y)
      exact edge_square_cancel (@IsIso.mono_of_iso _ _ _ _ _ hiso) (h₁ _ (h02 t) y) (h₀ _ (h12 t) _)
        (G.cell_comp τ y) (G'.cell_comp τ y)
        (cellApp_naturality (m _) (cellApp (D.cell τ) y)).symm
  · intro a b e he a' b' e' h x
    exact app_comm_of_eq m e e' h.symm (hS e he) x

end EdgeCocone

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {K : SSet.{w + 2}}
  {L : F.LinearStructure k} {Large : C → Prop} {hP : ∀ D : {D : C // P D}, ¬ Large D.1} {M : C}
  {T : CellMap k K}

namespace SliceReading

variable {R : SliceReading L Large hP M T} {E E' : Pr.{w, w, w + 1} k}
  {H H' : EdgeCocone T (single E)} {Q Q' : F.PathCocone M E.carrier}

/-- A cocone on the data reads as a cocone with an action of paths. -/
structure Reads (R : SliceReading L Large hP M T) (H : EdgeCocone T (single E))
    (Q : F.PathCocone M E.carrier) where
  /-- The isomorphism of legs. -/
  iso : ∀ D f, R.legFun H D f ≅ Q.cocone.leg D f
  comm : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) (x : F.obj D),
    (R.edgeIso H a f' γ).hom.app x ≫ (iso D' f').hom.app (((F.map D D').obj ⟨a⟩).obj x) =
      (iso D f).hom.app x ≫ (Q.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q.cocone.cell a f' (a ≫ f') rfl).hom.app x

/-- A cocone reads as the cocone with an action of paths that it gives. -/
def readsPathCocone (hF : F.IsStrictId) (H : EdgeCocone T (single E)) :
    Reads R H (R.pathCocone H hF) where
  iso _ _ := Iso.refl _
  comm a f' _ γ x := (Category.comp_id _).trans
    ((R.edgeIso_eq H hF a f' γ x).trans (Category.id_comp _).symm)

/-- Composition with a morphism out of the vertex. -/
def Reads.postcomp (r : Reads R H Q) (φ : single E ⟶ single E') (hφ : IsUnaryHom φ) :
    Reads R (H.postcomp φ hφ) (Q.postcomp (memb rfl rfl φ)) where
  iso D f := membComp (R.obj_vertex D f) rfl rfl (H.leg _) φ ≪≫
    Functor.isoWhiskerRight (r.iso D f) (memb rfl rfl φ)
  comm {D D'} a f' f γ x := by
    have h₁ := membTri_whiskerRight (R.obj_vertex D f) (R.obj_vertex D' f') rfl rfl
      (R.memb_map_edge a f' γ) (H.cell (R.edge a f' γ)) φ x
    have h₂ := congrArg (memb rfl rfl φ).map (r.comm a f' γ x)
    simp only [Functor.map_comp] at h₂
    rw [membTri_id_app, membTri_id_app] at h₁
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) rfl
      (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

theorem exists_app {S : K _⦋0⦌ → Sort*} (m : ∀ D f, S (R.vertex D f)) :
    ∃ app : ∀ a, S a, ∀ D f, app (R.vertex D f) = m D f := by
  refine ⟨Equiv.piCongrLeft S (Equiv.ofBijective _ R.vertex_bijective) fun p => m p.1 p.2,
    fun D f => ?_⟩
  exact Equiv.piCongrLeft_apply_apply S (Equiv.ofBijective _ R.vertex_bijective)
    (fun p => m p.1 p.2) ⟨D, f⟩

/-- An isomorphism of cocones with actions commutes with the isomorphisms at morphisms over
`M`. -/
theorem square_of_iso (n : Q ≅ Q') {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) (x : F.obj D) :
    (n.hom.hom.app D f).app x ≫ (Q'.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q'.cocone.cell a f' (a ≫ f') rfl).hom.app x =
      ((Q.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q.cocone.cell a f' (a ≫ f') rfl).hom.app x) ≫
          (n.hom.hom.app D' f').app (((F.map D D').obj ⟨a⟩).obj x) :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (n.hom.move_comm D γ) x).symm).trans (Category.assoc _ _ _))).trans
    ((congrArg (_ ≫ ·) (NatTrans.congr_app (n.hom.hom.comm a f' (a ≫ f') rfl) x)).trans
      (Category.assoc _ _ _).symm)

theorem edgeIso_symm (r : Reads R H Q) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) (x : F.obj D) :
    ((Q.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q.cocone.cell a f' (a ≫ f') rfl).hom.app x) ≫
          (r.iso D' f').inv.app (((F.map D D').obj ⟨a⟩).obj x) =
      (r.iso D f).inv.app x ≫ (R.edgeIso H a f' γ).hom.app x :=
  ((Iso.eq_inv_comp ((r.iso D f).app x)).2 ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq ((r.iso D' f').app (((F.map D D').obj ⟨a⟩).obj x))).2
      (r.comm a f' γ x).symm)))

/-- Maps of legs that commute with the isomorphisms at morphisms over `M` commute with the
action. -/
theorem move_square_of_edge {N : ∀ D f, Q.cocone.leg D f ≅ Q'.cocone.leg D f}
    (key : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')) (x : F.obj D),
      (N D f).hom.app x ≫ (Q'.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
          (Q'.cocone.cell a f' (a ≫ f') rfl).hom.app x =
        ((Q.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
          (Q.cocone.cell a f' (a ≫ f') rfl).hom.app x) ≫
            (N D' f').hom.app (((F.map D D').obj ⟨a⟩).obj x))
    {D : {D : C // P D}} {f g : D.1 ⟶ M} (γ : Path f g) (x : F.obj D) :
    (Q.action.move D γ ≫ (N D g).hom).app x = ((N D f).hom ≫ Q'.action.move D γ).app x := by
  suffices H : ∀ {g' : D.1 ⟶ M}, g' = 𝟙 D.1 ≫ g → ∀ γ : Path f g',
      (Q.action.move D γ).app x ≫ (N D g').hom.app x =
        (N D f).hom.app x ≫ (Q'.action.move D γ).app x from
    H (Category.id_comp g).symm γ
  rintro _ rfl γ
  have h₁ := key (𝟙 D.1) g γ x
  have h₀ := key (𝟙 D.1) g (Path.refl (𝟙 D.1 ≫ g)) x
  rw [PathCocone.classMove_mk, PathCocone.classMove_mk] at h₁ h₀
  change (N D _).hom.app x ≫ (Q'.action.move D γ).app x ≫ _ =
    ((Q.action.move D γ).app x ≫ _) ≫ _ at h₁
  change (N D _).hom.app x ≫ (Q'.action.move D (Path.refl _)).app x ≫ _ =
    ((Q.action.move D (Path.refl _)).app x ≫ _) ≫ _ at h₀
  rw [Q'.action.move_refl, Q.action.move_refl] at h₀
  rw [← cancel_mono ((Q'.cocone.cell (𝟙 D.1) g (𝟙 D.1 ≫ g) rfl).hom.app x)]
  simp only [Category.assoc, NatTrans.id_app, Category.id_comp] at h₀ h₁ ⊢
  rw [h₁, h₀]

/-- An isomorphism of cocones with actions gives one of cocones on the data. -/
theorem Reads.exists_hom (r : Reads R H Q) (r' : Reads R H' Q') (n : Q ≅ Q') :
    ∃ m : H ⟶ H', ∀ D f x, (membCell (R.obj_vertex D f) (rfl : single E = single E)
      (m.app (R.vertex D f))).hom.app x = (r.iso D f).hom.app x ≫
        (n.hom.hom.app D f).app x ≫ (r'.iso D f).inv.app x := by
  let θ := fun D f => r.iso D f ≪≫ PathCocone.appIso n D f ≪≫ (r'.iso D f).symm
  obtain ⟨app, happ⟩ := R.exists_app (S := fun a => H.leg a ⟶ H'.leg a) fun D f =>
    membLift (R.obj_vertex D f) rfl (H.isUnary_leg _) (H'.isUnary_leg _) (θ D f)
  have hθ : ∀ D f x, (membCell (R.obj_vertex D f) (rfl : single E = single E)
      (app (R.vertex D f))).hom.app x = (θ D f).hom.app x := fun D f x => by
    rw [happ]; exact membCell_membLift _ _ _ _ _ _
  refine ⟨⟨app, fun {a b} e x => EdgeCocone.comm_of_induction H H'
    (S := fun {a b} e => ∃ (D D' : {D : C // P D}) (α : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (γ : Path f (α ≫ f')), (R.edge α f' γ).edge = e.edge)
    (fun T' hT hS => R.induction T' hT fun {D D'} α f' {f} γ => hS _ ⟨D, D', α, f', f, γ, rfl⟩)
    app ?_ e x⟩, hθ⟩
  rintro a b e ⟨D, D', α, f', f, γ, he⟩
  refine EdgeCocone.app_comm_of_eq app _ _ he ((membTri_natural_iff (R.obj_vertex D f)
    (R.obj_vertex D' f') (rfl : single E = single E) (R.memb_map_edge α f' γ) (H.cell _)
      (H'.cell _) _ _).2 fun y => ?_)
  rw [hθ, hθ]
  exact edge_square_conj ((r.iso D f).symm.app y) ((r.iso D' f').symm.app _)
    ((r'.iso D f).symm.app y) ((r'.iso D' f').symm.app _) (edgeIso_symm r α f' γ y)
    (edgeIso_symm r' α f' γ y) (square_of_iso n α f' γ y)

/-- An isomorphism of cocones on the data gives one of cocones with actions. -/
theorem Reads.exists_iso (r : Reads R H Q) (r' : Reads R H' Q') (m : H ⟶ H') :
    ∃ n : Q ≅ Q', ∀ D f x, (n.hom.hom.app D f).app x = (r.iso D f).inv.app x ≫
      (membCell (R.obj_vertex D f) (rfl : single E = single E)
        (m.app (R.vertex D f))).hom.app x ≫ (r'.iso D f).hom.app x := by
  let N := fun D f => (r.iso D f).symm ≪≫ membCell (R.obj_vertex D f)
    (rfl : single E = single E) (m.app (R.vertex D f)) ≪≫ r'.iso D f
  have key : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')) (x : F.obj D),
      (N D f).hom.app x ≫ (Q'.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q'.cocone.cell a f' (a ≫ f') rfl).hom.app x =
      ((Q.classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x ≫
        (Q.cocone.cell a f' (a ≫ f') rfl).hom.app x) ≫
          (N D' f').hom.app (((F.map D D').obj ⟨a⟩).obj x) := by
    intro D D' a f' f γ x
    have h := (membTri_natural_iff (R.obj_vertex D f) (R.obj_vertex D' f')
      (rfl : single E = single E) (R.memb_map_edge a f' γ) (H.cell _) (H'.cell _) _ _).1
      (m.comm (R.edge a f' γ)) x
    exact edge_square_conj ((r.iso D f).app x) ((r.iso D' f').app _) ((r'.iso D f).app x)
      ((r'.iso D' f').app _) (r.comm a f' γ x) (r'.comm a f' γ x) h
  refine ⟨PathCocone.isoMk N (fun {D D'} a f' f w₀ => NatTrans.ext (funext fun x => ?_))
    (fun D {f g} γ => NatTrans.ext (funext fun x => ?_)), fun D f x => rfl⟩
  · subst w₀
    have h := key a f' (Path.refl (a ≫ f')) x
    rw [PathCocone.classMove_mk, PathCocone.classMove_mk] at h
    change (N D _).hom.app x ≫ (Q'.action.move D (Path.refl _)).app x ≫ _ =
      ((Q.action.move D (Path.refl _)).app x ≫ _) ≫ _ at h
    rw [Q'.action.move_refl, Q.action.move_refl] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans h).trans
      (congrArg (· ≫ _) (Category.id_comp _))
  · exact move_square_of_edge key γ x

/-- A cocone with the legs and isomorphisms of a cocone with an action of paths and linear legs
reads as that cocone. -/
def readsOfHEqCocone (R : SliceReading L Large hP M T) (Q : F.PathCocone M E.carrier)
    (hlin : ∀ D f, L.IsLinearLeg (E := asPresentable E) (Q.cocone.leg D f))
    (G : EdgeCocone T (single E))
    (hleg : ∀ D f, G.leg (R.vertex D f) ≍
      Hom.ofFunctor (C := asPr (L.value D)) (D := E) (Q.cocone.leg D f)
        ⟨(hlin D f).additive, (hlin D f).linear, (hlin D f).preservesColimits⟩)
    (hcell : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')), G.cell (R.edge a f' γ) ≍
        compCell (A := asPr (L.value D)) (B := asPr (L.value D')) (D := E)
          (H := Q.cocone.leg D f) (F := (F.map D D').obj ⟨a⟩) (G := Q.cocone.leg D' f')
          ⟨(hlin D f).additive, (hlin D f).linear, (hlin D f).preservesColimits⟩
          ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩
          ⟨(hlin D' f').additive, (hlin D' f').linear, (hlin D' f').preservesColimits⟩
          (Q.classMove D (Path.Homotopic.Quotient.mk γ) ≪≫
            Q.cocone.cell a f' (a ≫ f') rfl)) :
    Reads R G Q :=
    ⟨fun D f => eqToIso (memb_of_heq (R.obj_vertex D f) rfl (hleg D f)), fun {D D'} a f' f γ x => by
      refine Eq.trans ?_ ((membTri_of_heq (R.obj_vertex D f) (R.obj_vertex D' f') rfl
        (R.memb_map_edge a f' γ) (Ψ := Q.cocone.leg D' f') (R.map_edge a f' γ) (hleg D' f')
          (hleg D f)
          (hcell a f' γ) x).trans ?_)
      · rw [eqToIso.hom, eqToHom_app]
        rfl
      · rw [eqToIso.hom, eqToHom_app]
        rfl⟩

/-- A cocone with the legs and isomorphisms of a prescribed value reads as that of the value. -/
def readsOfHEq (R : SliceReading L Large hP M T) (p : L.Pick Large M)
    (G : EdgeCocone T (single p.value))
    (hleg : ∀ D f, G.leg (R.vertex D f) ≍
      Hom.ofFunctor (C := asPr (L.value D)) (D := p.value) (p.col.cocone.leg D f)
        ⟨(p.isLinearLeg D f).additive, (p.isLinearLeg D f).linear,
          (p.isLinearLeg D f).preservesColimits⟩)
    (hcell : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')), G.cell (R.edge a f' γ) ≍
        compCell (A := asPr (L.value D)) (B := asPr (L.value D')) (D := p.value)
          (H := p.col.cocone.leg D f) (F := (F.map D D').obj ⟨a⟩)
          (G := p.col.cocone.leg D' f')
          ⟨(p.isLinearLeg D f).additive, (p.isLinearLeg D f).linear,
            (p.isLinearLeg D f).preservesColimits⟩
          ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩
          ⟨(p.isLinearLeg D' f').additive, (p.isLinearLeg D' f').linear,
            (p.isLinearLeg D' f').preservesColimits⟩
          (p.col.classMove D (Path.Homotopic.Quotient.mk γ) ≪≫
            p.col.cocone.cell a f' (a ≫ f') rfl)) :
    Reads R G p.col :=
  readsOfHEqCocone R p.col p.isLinearLeg G hleg hcell

/-- The cocone of a prescribed value is universal. -/
theorem isUniversal (R : SliceReading L Large hP M T) (hF : F.IsStrictId) (hM : ¬ Large M)
    (p : L.Pick Large M) (G : EdgeCocone T (single p.value))
    (hleg : ∀ D f, G.leg (R.vertex D f) ≍
      Hom.ofFunctor (C := asPr (L.value D)) (D := p.value) (p.col.cocone.leg D f)
        ⟨(p.isLinearLeg D f).additive, (p.isLinearLeg D f).linear,
          (p.isLinearLeg D f).preservesColimits⟩)
    (hcell : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')), G.cell (R.edge a f' γ) ≍
        compCell (A := asPr (L.value D)) (B := asPr (L.value D')) (D := p.value)
          (H := p.col.cocone.leg D f) (F := (F.map D D').obj ⟨a⟩)
          (G := p.col.cocone.leg D' f')
          ⟨(p.isLinearLeg D f).additive, (p.isLinearLeg D f).linear,
            (p.isLinearLeg D f).preservesColimits⟩
          ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩
          ⟨(p.isLinearLeg D' f').additive, (p.isLinearLeg D' f').linear,
            (p.isLinearLeg D' f').preservesColimits⟩
          (p.col.classMove D (Path.Homotopic.Quotient.mk γ) ≪≫
            p.col.cocone.cell a f' (a ≫ f') rfl)) :
    G.IsUniversal := by
  let rG : Reads R G p.col := readsOfHEq R p G hleg hcell
  constructor
  · intro E' hE' G'
    obtain ⟨B, rfl⟩ : ∃ B, E' = PrOp.Fam.single B := ⟨_, eq_single_member hE'⟩
    let φ := p.out B (R.pathCocone G' hF) (R.isLinearLeg_legFun G') fun h => absurd h hM
    have hφ : IsUnaryHom (Hom.ofFunctor φ.fn φ.good) := fun i => Option.some_ne_none _
    obtain ⟨m, -⟩ := (rG.postcomp (Hom.ofFunctor φ.fn φ.good) hφ).exists_hom
      (readsPathCocone hF G') φ.filler
    exact ⟨_, hφ, ⟨m⟩⟩
  · intro E' hE' f g hf hg m
    obtain ⟨B, rfl⟩ : ∃ B, E' = PrOp.Fam.single B := ⟨_, eq_single_member hE'⟩
    have hΦ := additive_linear_preservesColimits_oneMap (rfl : single p.value = single p.value)
      (rfl : single B = single B) f hf
    have hΨ := additive_linear_preservesColimits_oneMap (rfl : single p.value = single p.value)
      (rfl : single B = single B) g hg
    obtain ⟨e, he⟩ := (rG.postcomp f hf).exists_iso (rG.postcomp g hg) m
    obtain ⟨θ, hθ, -⟩ := p.existsUnique B (fun h => absurd h hM) hΦ hΨ e
    refine ⟨membLift rfl rfl hf hg θ, fun a => ?_⟩
    suffices PrOp.Fam.whiskerLeft (G.leg a) (membLift rfl rfl hf hg θ) = m.app a from fun x =>
      (cellApp_whiskerLeft _ _ x).symm.trans (congrArg (cellApp · x) this)
    obtain ⟨⟨D, d⟩, rfl⟩ := R.vertex_bijective.surjective a
    refine membCell_injective (R.obj_vertex D d) (rfl : single B = single B) fun y => ?_
    refine (cancel_mono (((rG.postcomp g hg).iso D d).hom.app y)).1 ?_
    refine Eq.trans ?_ ((Iso.eq_inv_comp (((rG.postcomp f hf).iso D d).app y)).1
      ((hθ D d y).trans (he D d y)))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (membCell_whiskerLeft
      (R.obj_vertex D d) rfl rfl (G.leg _) _ y)).trans (Category.assoc _ _ _))).trans ?_
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
    refine (congrArg (· ≫ _) (membCell_membLift _ _ _ _ _ _)).trans ?_
    exact (θ.hom.naturality _).symm
  · intro E' hE' f g hg γ γ' h
    obtain ⟨B, rfl⟩ : ∃ B, E' = PrOp.Fam.single B := ⟨_, eq_single_member hE'⟩
    have hf := IsUnaryHom.of_hom γ hg
    have hΦ := additive_linear_preservesColimits_oneMap (rfl : single p.value = single p.value)
      (rfl : single B = single B) f hf
    have hΨ := additive_linear_preservesColimits_oneMap (rfl : single p.value = single p.value)
      (rfl : single B = single B) g hg
    let θ : ∀ γ : f ⟶ g, memb rfl rfl f ≅ memb rfl rfl g := membCell rfl rfl
    let e : p.col.postcomp (memb rfl rfl f) ≅ p.col.postcomp (memb rfl rfl g) :=
      PathCocone.isoMk (fun D d => Functor.isoWhiskerLeft (p.col.cocone.leg D d) (θ γ))
        (fun a f' d w₀ => NatTrans.ext (funext fun z =>
          ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
            ((θ γ).hom.naturality ((p.col.cocone.cell a f' d w₀).hom.app z)).symm).trans
              (congrArg (· ≫ _) (Category.comp_id _).symm)))
        (fun D {d d'} q => NatTrans.ext (funext fun z =>
          (θ γ).hom.naturality ((p.col.action.move D q).app z)))
    obtain ⟨θ₀, -, hu⟩ := p.existsUnique B (fun h => absurd h hM) hΦ hΨ e
    refine membCell_injective rfl rfl fun y =>
      congrArg (fun i => i.hom.app y) ((hu (θ γ) fun _ _ _ => rfl).trans
        (hu (θ γ') fun D d x => ?_).symm)
    have hz : (oneIncl (rfl : single p.value = single p.value)).obj ((p.col.cocone.leg D d).obj x) =
        (Hom.functor (G.leg (R.vertex D d))).obj ((oneIncl (R.obj_vertex D d)).obj x) := by
      rw [← memb_of_heq (R.obj_vertex D d) rfl (hleg D d)]
      exact Functor.congr_obj (oneEval_comp_oneIncl (rfl : single p.value = single p.value)) _
    change (oneEval rfl).map (cellApp γ' _) = (oneEval rfl).map (cellApp γ _)
    refine congrArg (oneEval rfl).map ?_
    refine (app_of_eq γ'.1.hom hz).trans (Eq.trans ?_ (app_of_eq γ.1.hom hz).symm)
    exact congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (h _ _).symm

end SliceReading

end FactorizationHomology.Bridge

end
