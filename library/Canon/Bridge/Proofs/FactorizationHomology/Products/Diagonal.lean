/-
Maps to the simplicial set of families whose members do not interact.
-/
import Canon.Lemmas.PrOperad.CellMap.Comap
import Canon.Bridge.Proofs.FactorizationHomology.Products.CoCartesian

/-!
# Data of maps to a fibre of the families of categories

Data of a map from a simplicial set to `PrOp k` lie over a pointed set `⟨n⟩` exactly when they
are those of `n` data of categories, cocontinuous linear functors and natural isomorphisms
(`FactorizationHomology.Bridge.exists_prodMap_eq`,
`FactorizationHomology.Bridge.prodMap_injective`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam
  InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

section Eval

/-- Composition with a projection of a product of categories with objects is bijective on
natural transformations. -/
theorem bijective_whiskerLeft_eval {n : ℕ} (C : Fin n → Pr.{w, w, w+1} k) (i : Fin n) {D : Type*}
    [Category D] (G G' : (C i).carrier ⥤ D) :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft (Pi.eval (fun j => (C j).carrier) i) η := by
  have hne := fun j => nonempty_carrier (C j)
  let x₀ : ∀ j, (C j).carrier := fun j => (hne j).some
  have hs : ∀ y, (PrTensor.single x₀ i).obj y i = y := fun y =>
    Functor.congr_obj (single_comp_eval_self x₀ i) y
  refine ⟨fun η η' h => NatTrans.ext (funext fun y => ?_), fun θ => ?_⟩
  · have h' := congr_app h ((PrTensor.single x₀ i).obj y)
    have e : ∀ z, z = y → η.app z = η'.app z → η.app y = η'.app y := by
      rintro z rfl h
      exact h
    exact e _ (hs y) h'
  · let η : G ⟶ G' := eqToHom (by rw [← Functor.assoc, single_comp_eval_self]; rfl) ≫
      Functor.whiskerLeft (PrTensor.single x₀ i) θ ≫
        eqToHom (by rw [← Functor.assoc, single_comp_eval_self]; rfl)
    refine ⟨η, NatTrans.ext (funext fun x => ?_)⟩
    classical
    let v : (PrTensor.single x₀ i).obj (x i) ⟶ x := fun j =>
      if h : j = i then eqToHom (by subst h; exact hs _) else 0
    have hv : v i = eqToHom (hs (x i)) := dif_pos rfl
    have hn := θ.naturality v
    simp only [Functor.comp_map] at hn
    rw [show (Pi.eval (fun j => (C j).carrier) i).map v = eqToHom (hs (x i)) from hv] at hn
    erw [eqToHom_map, eqToHom_map] at hn
    change η.app (x i) = θ.app x
    simp only [η, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app]
    exact ((eqToHom_comp_iff _ _ _).1 hn).symm

end Eval

/-! ### Morphisms that treat every member by itself -/

section PiHom

variable {n : ℕ} {C D E : Fin n → Pr.{w, w, w+1} k}

theorem isCocontinuousMultilinear_eval_single (F : ∀ i, (C i).carrier ⥤ (D i).carrier)
    (hF : ∀ i, Canon.IsCocontinuousLinear k (F i)) (j : Fin n) :
    IsCocontinuousMultilinear k
      (Pi.eval (fun i : {i : Fin n // some i = some j} => (C i.1).carrier) ⟨j, rfl⟩ ⋙ F j) := by
  intro i x
  obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
  obtain ⟨_, _, _⟩ := hF j
  rw [← Functor.assoc, single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The morphism of families that applies a functor to each member. -/
def piHom (F : ∀ i, (C i).carrier ⥤ (D i).carrier)
    (hF : ∀ i, Canon.IsCocontinuousLinear k (F i)) : PrOp.Fam.of C ⟶ PrOp.Fam.of D :=
  Hom.mk' (X := PrOp.Fam.of C) (Y := PrOp.Fam.of D) some
    (fun j => Pi.eval (fun i : {i : Fin n // some i = some j} => (C i.1).carrier) ⟨j, rfl⟩ ⋙ F j)
    (isCocontinuousMultilinear_eval_single F hF)

/-- A morphism over the identity map of indices treats every member by itself. -/
theorem exists_eq_piHom (f : PrOp.Fam.of C ⟶ PrOp.Fam.of D) (hf : Hom.index f = some) :
    ∃ (F : ∀ i, (C i).carrier ⥤ (D i).carrier) (hF : ∀ i, Canon.IsCocontinuousLinear k (F i)),
      f = piHom F hF := by
  choose F hF hFeq using exists_functor_of_index_eq_some f hf
  exact ⟨F, hF, Hom.ext' hf (Functor.pi_ext _ _ hFeq)⟩

/-- The morphism that treats every member by itself determines its functors. -/
theorem piHom_injective {F F' : ∀ i, (C i).carrier ⥤ (D i).carrier}
    {hF : ∀ i, Canon.IsCocontinuousLinear k (F i)}
    {hF' : ∀ i, Canon.IsCocontinuousLinear k (F' i)} (h : piHom F hF = piHom F' hF') : F = F' := by
  funext i
  have hne := fun j => nonempty_carrier (C j)
  let x₀ : ∀ j, (C j).carrier := fun j => (hne j).some
  have h' : Pi.eval (fun j => (C j).carrier) i ⋙ F i = Pi.eval (fun j => (C j).carrier) i ⋙ F' i :=
    congrArg (fun u => Hom.functor u ⋙ Pi.eval (fun j => (PrOp.Fam.of D).cat j) i) h
  have := congrArg (fun G => PrTensor.single x₀ i ⋙ G) h'
  simpa only [← Functor.assoc, single_comp_eval_self, Functor.id_comp] using this

/-- The 2-cell to a composite of morphisms that treat every member by itself. -/
def piCell {E' : Fin n → Pr.{w, w, w+1} k} {H : ∀ i, (C i).carrier ⥤ (E' i).carrier}
    {F : ∀ i, (C i).carrier ⥤ (D i).carrier} {G : ∀ i, (D i).carrier ⥤ (E' i).carrier}
    {hH : ∀ i, Canon.IsCocontinuousLinear k (H i)}
    {hF : ∀ i, Canon.IsCocontinuousLinear k (F i)}
    {hG : ∀ i, Canon.IsCocontinuousLinear k (G i)} (α : ∀ i, H i ≅ F i ⋙ G i) :
    piHom H hH ⟶ piHom F hF ≫ piHom G hG :=
  ⟨NatIso.pi' fun i => Functor.isoWhiskerLeft (Pi.eval (fun j => (C j).carrier) i) (α i),
    fst_eq_of_index_eq (f := piHom H hH) (g := piHom F hF ≫ piHom G hG) rfl⟩

theorem cellApp_piCell {E' : Fin n → Pr.{w, w, w+1} k} {H : ∀ i, (C i).carrier ⥤ (E' i).carrier}
    {F : ∀ i, (C i).carrier ⥤ (D i).carrier} {G : ∀ i, (D i).carrier ⥤ (E' i).carrier}
    {hH : ∀ i, Canon.IsCocontinuousLinear k (H i)}
    {hF : ∀ i, Canon.IsCocontinuousLinear k (F i)}
    {hG : ∀ i, Canon.IsCocontinuousLinear k (G i)} (α : ∀ i, H i ≅ F i ⋙ G i)
    (x : (PrOp.Fam.of C).total) (i : Fin n) :
    cellApp (piCell (hH := hH) (hF := hF) (hG := hG) α) x i = (α i).hom.app (x i) :=
  rfl

/-- A 2-cell to a composite of morphisms that treat every member by itself is given by 2-cells
at the members. -/
theorem exists_eq_piCell {E' : Fin n → Pr.{w, w, w+1} k}
    {H : ∀ i, (C i).carrier ⥤ (E' i).carrier}
    {F : ∀ i, (C i).carrier ⥤ (D i).carrier} {G : ∀ i, (D i).carrier ⥤ (E' i).carrier}
    {hH : ∀ i, Canon.IsCocontinuousLinear k (H i)}
    {hF : ∀ i, Canon.IsCocontinuousLinear k (F i)}
    {hG : ∀ i, Canon.IsCocontinuousLinear k (G i)} (a : piHom H hH ⟶ piHom F hF ≫ piHom G hG) :
    ∃ α : ∀ i, H i ≅ F i ⋙ G i, a = piCell α := by
  have key : ∀ i, ∃ α : H i ≅ F i ⋙ G i,
      Functor.whiskerLeft (Pi.eval (fun j => (C j).carrier) i) α.hom =
        Functor.whiskerRight a.1.hom (Pi.eval (fun j => (PrOp.Fam.of E').cat j) i) := by
    intro i
    obtain ⟨p, hp⟩ := (bijective_whiskerLeft_eval C i (H i) (F i ⋙ G i)).2
      (Functor.whiskerRight a.1.hom (Pi.eval (fun j => (PrOp.Fam.of E').cat j) i))
    obtain ⟨q, hq⟩ := (bijective_whiskerLeft_eval C i (F i ⋙ G i) (H i)).2
      (Functor.whiskerRight a.1.inv (Pi.eval (fun j => (PrOp.Fam.of E').cat j) i))
    refine ⟨⟨p, q, (bijective_whiskerLeft_eval C i _ _).1 (NatTrans.ext (funext fun x => ?_)),
      (bijective_whiskerLeft_eval C i _ _).1 (NatTrans.ext (funext fun x => ?_))⟩, hp⟩
    · exact (congrArg₂ (· ≫ ·) (congr_app hp x) (congr_app hq x)).trans
        (congrFun (congr_app a.1.hom_inv_id x) i)
    · exact (congrArg₂ (· ≫ ·) (congr_app hq x) (congr_app hp x)).trans
        (congrFun (congr_app a.1.inv_hom_id x) i)
  choose α hα using key
  exact ⟨α, cell_ext fun x => funext fun i => (congr_app (hα i) x).symm⟩

end PiHom

/-! ### Data of categories and functors -/

/-- Data of a map from a simplicial set to the 2-category of locally presentable linear
categories, cocontinuous linear functors and natural isomorphisms. -/
structure LinData (k : Type w) [CommRing k] (K : SSet.{w + 2}) where
  /-- The category at a vertex. -/
  obj : K _⦋0⦌ → Pr.{w, w, w+1} k
  /-- The functor at an edge. -/
  map : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → ((obj a).carrier ⥤ (obj b).carrier)
  isCocontinuousLinear_map : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
    Canon.IsCocontinuousLinear k (map e)
  /-- The isomorphism at a triangle. -/
  cell : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c},
    SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ → (map e₀₂ ≅ map e₀₁ ⋙ map e₁₂)
  map_id : ∀ a : K _⦋0⦌, map (SSet.Edge.id a) = 𝟭 _
  cell_idComp : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (y : (obj a).carrier),
    (cell (SSet.Edge.CompStruct.idComp e)).hom.app y = eqToHom (by rw [map_id]; rfl)
  cell_compId : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (y : (obj a).carrier),
    (cell (SSet.Edge.CompStruct.compId e)).hom.app y = eqToHom (by rw [map_id]; rfl)
  cocycle : ∀ {a b c d : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₂₃ : SSet.Edge c d} {e₀₂ : SSet.Edge a c} {e₁₃ : SSet.Edge b d} {e₀₃ : SSet.Edge a d}
    (h₃ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀ : SSet.Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (h₁ : SSet.Edge.CompStruct e₀₂ e₂₃ e₀₃) (h₂ : SSet.Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (τ : K _⦋3⦌), K.δ 0 τ = h₀.simplex → K.δ 1 τ = h₁.simplex → K.δ 2 τ = h₂.simplex →
      K.δ 3 τ = h₃.simplex → ∀ y : (obj a).carrier,
        (cell h₁).hom.app y ≫ (map e₂₃).map ((cell h₃).hom.app y) =
          (cell h₂).hom.app y ≫ (cell h₀).hom.app ((map e₀₁).obj y)

/-- A component of an identity of morphisms of families. -/
theorem eqToHom_family_apply {n : ℕ} {C : Fin n → Pr.{w, w, w+1} k} {x y : ∀ i, (C i).carrier}
    (h : x = y) (i : Fin n) : eqToHom h i = eqToHom (congrFun h i) := by
  subst h
  rfl

variable {n : ℕ} {K L : SSet.{w + 2}}

/-- The data of the families of `n` given data. -/
@[implicit_reducible] def prodMap (Q : Fin n → LinData k K) : CellMap k K where
  obj a := PrOp.Fam.of fun i => (Q i).obj a
  map e := piHom (fun i => (Q i).map e) fun i => (Q i).isCocontinuousLinear_map e
  cell t := piCell fun i => (Q i).cell t
  map_id a := Hom.ext' rfl (Functor.pi_ext _ _ fun i => by
    change Pi.eval (fun j => ((Q j).obj a).carrier) i ⋙ (Q i).map (SSet.Edge.id a) =
      Pi.eval (fun j => ((Q j).obj a).carrier) i
    rw [(Q i).map_id]
    rfl)
  cell_idComp e := cell_ext fun x => funext fun i => by
    rw [cellApp_eqToHom, cellApp_piCell, eqToHom_family_apply]
    exact (Q i).cell_idComp e _
  cell_compId e := cell_ext fun x => funext fun i => by
    rw [cellApp_eqToHom, cellApp_piCell, eqToHom_family_apply]
    exact (Q i).cell_compId e _
  cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x := funext fun i =>
    (Q i).cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ (x i)

/-- The restriction of data along a map of simplicial sets. -/
@[implicit_reducible] def LinData.comap (Q : LinData k K) (f : L ⟶ K) : LinData k L where
  obj a := Q.obj (f.app _ a)
  map e := Q.map (e.map f)
  isCocontinuousLinear_map e := Q.isCocontinuousLinear_map (e.map f)
  cell t := Q.cell (t.map f)
  map_id a := by
    rw [show (SSet.Edge.id a).map f = SSet.Edge.id (f.app _ a) from SSet.Edge.map_id a f]
    exact Q.map_id _
  cell_idComp {a b} e y := by
    have h := congrArg (fun u => cellApp u (fun _ => y) (0 : Fin 1))
      (((prodMap fun _ : Fin 1 => Q).comap f).cell_idComp e)
    simp only [cellApp_eqToHom] at h
    exact h.trans (eqToHom_family_apply (C := fun _ : Fin 1 => Q.obj (f.app _ b)) _ _)
  cell_compId {a b} e y := by
    have h := congrArg (fun u => cellApp u (fun _ => y) (0 : Fin 1))
      (((prodMap fun _ : Fin 1 => Q).comap f).cell_compId e)
    simp only [cellApp_eqToHom] at h
    exact h.trans (eqToHom_family_apply (C := fun _ : Fin 1 => Q.obj (f.app _ b)) _ _)
  cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ y :=
    Q.cocycle (h₃.map f) (h₀.map f) (h₁.map f) (h₂.map f) (f.app _ τ)
      ((SSet.δ_naturality_apply f 0 τ).symm.trans (congrArg (fun s => f.app _ s) t₀))
      ((SSet.δ_naturality_apply f 1 τ).symm.trans (congrArg (fun s => f.app _ s) t₁))
      ((SSet.δ_naturality_apply f 2 τ).symm.trans (congrArg (fun s => f.app _ s) t₂))
      ((SSet.δ_naturality_apply f 3 τ).symm.trans (congrArg (fun s => f.app _ s) t₃)) y

theorem comap_prodMap (Q : Fin n → LinData k K) (f : L ⟶ K) :
    (prodMap Q).comap f = prodMap fun i => (Q i).comap f :=
  rfl

/-- Data with equal categories, functors and isomorphisms are equal. -/
theorem LinData.ext' {R R' : LinData k K} (hobj : ∀ a, R.obj a = R'.obj a)
    (hmap : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), HEq (R.map e) (R'.map e))
    (hcell : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
      {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (y : (R.obj a).carrier)
      (y' : (R'.obj a).carrier), HEq y y' →
        HEq ((R.cell t).hom.app y) ((R'.cell t).hom.app y')) : R = R' := by
  obtain ⟨o, F, hF, c, _, _, _, _⟩ := R
  obtain ⟨o', F', hF', c', _, _, _, _⟩ := R'
  obtain rfl : o = o' := funext hobj
  obtain rfl : @F = @F' := by
    funext a b e
    exact eq_of_heq (hmap e)
  obtain rfl : @c = @c' := by
    funext a b c₀ e₀₁ e₁₂ e₀₂ t
    exact Iso.ext (NatTrans.ext (funext fun y => eq_of_heq (hcell t y y HEq.rfl)))
  rfl

/-- Data with the same families are equal. -/
theorem prodMap_injective : Function.Injective (prodMap : (Fin n → LinData k K) → CellMap k K) := by
  intro Q Q' h
  have hobj : ∀ i a, (Q i).obj a = (Q' i).obj a := fun i a =>
    congrFun (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun D : CellMap k K => D.obj a) h)).2) i
  funext i
  refine LinData.ext' (hobj i) (fun {a b} e => ?_) fun {a b c e₀₁ e₁₂ e₀₂} t y y' hy => ?_
  · have key : ∀ (C C' D D' : Fin n → Pr.{w, w, w+1} k)
        (G : ∀ i, (C i).carrier ⥤ (D i).carrier) (hG) (G' : ∀ i, (C' i).carrier ⥤ (D' i).carrier)
        (hG'), C = C' → D = D' →
        HEq (piHom (k := k) G hG) (piHom (k := k) G' hG') → HEq (G i) (G' i) := by
      rintro C C' D D' G hG G' hG' rfl rfl h'
      rw [piHom_injective (eq_of_heq h')]
    exact key _ _ _ _ _ (fun j => (Q j).isCocontinuousLinear_map e) _
      (fun j => (Q' j).isCocontinuousLinear_map e) (funext fun i => hobj i a)
      (funext fun i => hobj i b) (congr_arg_heq (fun D : CellMap k K => D.map e) h)
  · -- the coordinate of the cell at families through the given objects
    have key : ∀ (R R' : CellMap k K), R = R' → ∀ (x : (R.obj a).total) (x' : (R'.obj a).total)
        (j : Fin (R.obj c).1) (j' : Fin (R'.obj c).1), HEq x x' → HEq j j' →
        HEq (cellApp (R.cell t) x j) (cellApp (R'.cell t) x' j') := by
      rintro R R' rfl x x' j j' hx hj
      obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hj
      rfl
    have hne := fun j => nonempty_carrier ((Q j).obj a)
    obtain ⟨x, rfl⟩ : ∃ x : ∀ j, ((Q j).obj a).carrier, x i = y :=
      ⟨(PrTensor.single (fun j => (hne j).some) i).obj y,
        Functor.congr_obj (single_comp_eval_self (C := fun j => ((Q j).obj a).carrier)
          (fun j => (hne j).some) i) y⟩
    let x' : ∀ j, ((Q' j).obj a).carrier := fun j =>
      cast (congrArg (fun P : Pr.{w, w, w+1} k => P.carrier) (hobj j a)) (x j)
    obtain rfl : x' i = y' := eq_of_heq ((cast_heq _ _).trans hy)
    exact key _ _ h x x' i i (Function.hfunext rfl fun j j' hj => by
      obtain rfl := eq_of_heq hj
      exact (cast_heq _ _).symm) HEq.rfl

/-- Data lie over the pointed set with `n` points when every family has `n` members and every
morphism keeps the indices. -/
structure IsDiag (n : ℕ) (D : CellMap k K) : Prop where
  card_obj : ∀ a, (D.obj a).1 = n
  index_map : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (i : Fin (D.obj a).1),
    (Hom.index (D.map e) i).map Fin.val = some i.val

/-- **Data over the pointed set with `n` points are those of `n` data of categories and
functors.** -/
theorem exists_prodMap_eq {D : CellMap k K} (h : IsDiag n D) :
    ∃ Q : Fin n → LinData k K, prodMap Q = D := by
  obtain ⟨obj, map, cell, map_id, cell_idComp, cell_compId, cocycle⟩ := D
  obtain ⟨hn, hi⟩ := h
  obtain ⟨C, rfl⟩ : ∃ C : K _⦋0⦌ → Fin n → Pr.{w, w, w+1} k,
      obj = fun a => PrOp.Fam.of (C a) := by
    have key : ∀ X : PrOp.Fam.{w} k, X.1 = n → ∃ C, X = PrOp.Fam.of (C : Fin n → _) := by
      rintro ⟨m, C⟩ (rfl : m = n)
      exact ⟨C, rfl⟩
    choose C hC using fun a => key (obj a) (hn a)
    exact ⟨C, funext hC⟩
  have hsome : ∀ {a b} (e : SSet.Edge a b), Hom.index (map e) = some := fun e => funext fun i => by
    obtain ⟨j, hj, hji⟩ := Option.map_eq_some_iff.1 (hi e i)
    exact hj.trans (congrArg some (Fin.ext hji))
  have hp : ∀ (p : Σ a : K _⦋0⦌, Σ b : K _⦋0⦌, SSet.Edge a b), ∃ (F : ∀ i, _) (hF : ∀ i, _),
      map p.2.2 = piHom (C := C p.1) (D := C p.2.1) F hF :=
    fun p => exists_eq_piHom (map p.2.2) (hsome p.2.2)
  choose F hF hFeq using hp
  obtain rfl : @map = fun {a b} e => piHom (F ⟨a, b, e⟩) (hF ⟨a, b, e⟩) :=
    funext fun a => funext fun b => funext fun e => hFeq ⟨a, b, e⟩
  have hc : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
      {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂),
      ∃ α, cell t = piCell α := by
    intro a b c e₀₁ e₁₂ e₀₂ t
    exact exists_eq_piCell _
  have hcell : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
      {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (x : (PrOp.Fam.of (C a)).total)
      (i : Fin n), cellApp (cell t) x i = ((hc t).choose i).hom.app (x i) := fun t x i =>
    congrArg (fun u => cellApp u x i) (hc t).choose_spec
  have hne := fun (a : K _⦋0⦌) j => nonempty_carrier (C a j)
  have hpt : ∀ (a : K _⦋0⦌) i (y : (C a i).carrier), ∃ x : (PrOp.Fam.of (C a)).total, x i = y :=
    fun a i y => ⟨(PrTensor.single (fun j => (hne a j).some) i).obj y,
      Functor.congr_obj (single_comp_eval_self (C := fun j => (C a j).carrier)
        (fun j => (hne a j).some) i) y⟩
  refine ⟨fun i =>
    { obj := fun a => C a i
      map := fun {a b} e => F ⟨a, b, e⟩ i
      isCocontinuousLinear_map := fun e => hF _ i
      cell := fun t => (hc t).choose i
      map_id := fun a => congrFun (piHom_injective (F' := fun j => 𝟭 (C a j).carrier)
        (hF' := fun j => ⟨inferInstance, inferInstance, inferInstance⟩)
        ((map_id a).trans (Hom.ext' rfl rfl))) i
      cell_idComp := fun {a b} e y => ?_
      cell_compId := fun {a b} e y => ?_
      cocycle := fun h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ y => ?_ }, ?_⟩
  · obtain ⟨x, rfl⟩ := hpt a i y
    have h' := congrArg (fun u => cellApp u x i) (cell_idComp e)
    simp only [cellApp_eqToHom] at h'
    exact (hcell _ x i).symm.trans (h'.trans (eqToHom_family_apply (C := C b) _ i))
  · obtain ⟨x, rfl⟩ := hpt a i y
    have h' := congrArg (fun u => cellApp u x i) (cell_compId e)
    simp only [cellApp_eqToHom] at h'
    exact (hcell _ x i).symm.trans (h'.trans (eqToHom_family_apply (C := C b) _ i))
  · obtain ⟨x, rfl⟩ := hpt _ i y
    have h' := congrFun (cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x) i
    rw [← hcell, ← hcell, ← hcell]
    exact h'.trans (congrArg (_ ≫ ·) (hcell h₀ _ i))
  · exact CellMap.ext_of_tri fun t => congrArg (fun u => Tri.mk _ _ _ _ _ _ u)
      (hc t).choose_spec.symm

end FactorizationHomology.Bridge
