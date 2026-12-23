/-
The category of the morphisms of families read as given morphisms of categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pseudo

/-!
# Coherent data read at given values

Coherent data on families give a morphism of families of categories for a morphism of families.
At the standard families one wants to read it as a standard morphism between standard families.

* `FamPseudo.Frame`: a family with the categories in terms of which its value is written.
* `FamPseudo.Frame.val`: the values of morphisms and classes of paths between frames.
* `FamPseudo.Reading`: a morphism of families with a morphism of categories and an isomorphism
  from the value; they are the morphisms of a category.
* `FamPseudo.Reading.cell`: the isomorphism of readings given by a class of paths, compatible
  with concatenation and composition.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

namespace FamPseudo

variable (V : FamPseudo k U hC P)

/-- A family of objects with the property and the categories in terms of which its value is
written. -/
structure Frame where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  obj : Fin card → C
  mem : ∀ i, P (obj i)
  /-- The categories. -/
  cat : Fin card → Pr.{w, w, w+1} k
  value_eq : ∀ i, V.value (obj i) (mem i) = cat i

namespace Frame

variable {V}

/-- The family of a frame. -/
abbrev fam (F : V.Frame) : FamIn U hC P :=
  ⟨⟨F.card, F.obj⟩, F.mem⟩

/-- The categories of a frame, as a family. -/
abbrev cats (F : V.Frame) : PrOp.Fam.{w} k :=
  PrOp.Fam.of F.cat

theorem obj_fam_eq (F : V.Frame) : V.obj F.fam = F.cats :=
  congrArg PrOp.Fam.of (funext F.value_eq)

/-- The values between families, written in other families of categories. -/
def valAt {X Y : FamIn U hC P} {Φ Ψ : PrOp.Fam.{w} k} (hX : V.obj X = Φ) (hY : V.obj Y = Ψ) :
    FundamentalGroupoid (X.1 ⟶ Y.1) ⥤ (Φ ⟶ Ψ) :=
  match hX, hY with
  | rfl, rfl => V.val X Y

/-- The values of morphisms and classes of paths between frames. -/
def val (F G : V.Frame) : FundamentalGroupoid (F.fam.1 ⟶ G.fam.1) ⥤ (F.cats ⟶ G.cats) :=
  valAt F.obj_fam_eq G.obj_fam_eq

/-- The comparison for a composite, written in other families of categories. -/
def compAt {X Y Z : FamIn U hC P} {Φ Ψ Ω : PrOp.Fam.{w} k} (hX : V.obj X = Φ) (hY : V.obj Y = Ψ)
    (hZ : V.obj Z = Ω) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    (valAt hX hZ).obj ⟨f ≫ g⟩ ⟶ (valAt hX hY).obj ⟨f⟩ ≫ (valAt hY hZ).obj ⟨g⟩ := by
  subst hX hY hZ
  exact V.comp f g

/-- The comparison for a composite between frames. -/
def comp {F G H : V.Frame} (f : F.fam.1 ⟶ G.fam.1) (g : G.fam.1 ⟶ H.fam.1) :
    (val F H).obj ⟨f ≫ g⟩ ⟶ (val F G).obj ⟨f⟩ ≫ (val G H).obj ⟨g⟩ :=
  compAt _ _ _ f g

theorem val_id (F : V.Frame) : (val F F).obj ⟨𝟙 F.fam.1⟩ = 𝟙 F.cats := by
  have h : ∀ {X : FamIn U hC P} {Φ} (hX : V.obj X = Φ), (valAt hX hX).obj ⟨𝟙 X.1⟩ = 𝟙 Φ := by
    intro X Φ hX
    subst hX
    exact V.val_id X
  exact h F.obj_fam_eq

theorem index_val {F G : V.Frame} (f : F.fam.1 ⟶ G.fam.1) :
    PrOp.Fam.Hom.index ((val F G).obj ⟨f⟩) = OperadicNerve.Fam.Hom.index f := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  exact V.index_val (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) f

theorem comp_natural {F G H : V.Frame} {f f' : F.fam.1 ⟶ G.fam.1} {g g' : G.fam.1 ⟶ H.fam.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') :
    (val F H).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩) (classComp α β) ≫ comp f' g' =
      comp f g ≫ hcomp ((val F G).map (X := ⟨f⟩) (Y := ⟨f'⟩) α)
        ((val G H).map (X := ⟨g⟩) (Y := ⟨g'⟩) β) := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  obtain ⟨l, e, he, q, hq⟩ := H
  obtain rfl := funext hq
  refine cell_ext fun x => ?_
  rw [cellApp_comp, cellApp_comp, cellApp_hcomp']
  exact V.comp_natural (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) (Z := ⟨⟨l, e⟩, he⟩) α β x

theorem comp_assoc {F G H K : V.Frame} (f : F.fam.1 ⟶ G.fam.1) (g : G.fam.1 ⟶ H.fam.1)
    (h : H.fam.1 ⟶ K.fam.1) :
    comp (f ≫ g) h ≫ whiskerRight (comp f g) ((val H K).obj ⟨h⟩) =
      eqToHom (congrArg (fun t => (val F K).obj ⟨t⟩) (Category.assoc f g h)) ≫
        comp f (g ≫ h) ≫ whiskerLeft ((val F G).obj ⟨f⟩) (comp g h) ≫
          eqToHom (Category.assoc _ _ _).symm := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  obtain ⟨l, e, he, q, hq⟩ := H
  obtain rfl := funext hq
  obtain ⟨p, s, hs, r, hr⟩ := K
  obtain rfl := funext hr
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerRight, cellApp_whiskerLeft, cellApp_eqToHom,
    eqToHom_refl, Category.comp_id]
  exact V.comp_assoc (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) (Z := ⟨⟨l, e⟩, he⟩)
    (T := ⟨⟨p, s⟩, hs⟩) f g h x

theorem comp_id_left {F G : V.Frame} (g : F.fam.1 ⟶ G.fam.1) :
    comp (𝟙 F.fam.1) g = eqToHom (by rw [val_id, Category.id_comp, Category.id_comp]) := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  exact V.comp_id_left (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) g

theorem comp_id_right {F G : V.Frame} (f : F.fam.1 ⟶ G.fam.1) :
    comp f (𝟙 G.fam.1) = eqToHom (by rw [val_id, Category.comp_id, Category.comp_id]) := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  exact V.comp_id_right (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) f

end Frame

/-- A morphism of families, a morphism of the categories and an isomorphism from the value. -/
structure Reading {V : FamPseudo k U hC P} (F G : V.Frame) where
  /-- The morphism of families. -/
  hom : F.fam.1 ⟶ G.fam.1
  /-- The morphism of the categories. -/
  read : F.cats ⟶ G.cats
  /-- The isomorphism from the value. -/
  iso : (Frame.val F G).obj ⟨hom⟩ ⟶ read

namespace Reading

variable {V} {F G H K : V.Frame}

theorem ext' {r r' : Reading F G} (h : r.hom = r'.hom) (h' : r.read = r'.read)
    (e : r.iso ≫ eqToHom h' =
      eqToHom (congrArg (fun t => (Frame.val F G).obj ⟨t⟩) h) ≫ r'.iso) : r = r' := by
  obtain ⟨f, R, η⟩ := r
  obtain ⟨f', R', η'⟩ := r'
  obtain rfl : f = f' := h
  obtain rfl : R = R' := h'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e
  rw [e]

theorem eqToHom_comp_hcomp_left {X Y : PrOp.Fam.{w} k} {u : X ⟶ X} (hu : u = 𝟙 X) {f g : X ⟶ Y}
    {p : X ⟶ Y} (a : f ⟶ g) (e : p = u ≫ f) (e₁ : 𝟙 X ≫ g = g) (e₂ : p = f) :
    (eqToHom e ≫ hcomp (eqToHom hu) a) ≫ eqToHom e₁ = eqToHom e₂ ≫ a := by
  subst hu e₂
  refine cell_ext fun x => ?_
  change (𝟙 _ ≫ (cellApp a x ≫ (Hom.functor g).map (𝟙 x))) ≫ 𝟙 _ = 𝟙 _ ≫ cellApp a x
  rw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem eqToHom_comp_hcomp_right {X Y : PrOp.Fam.{w} k} {u : Y ⟶ Y} (hu : u = 𝟙 Y) {f g : X ⟶ Y}
    {p : X ⟶ Y} (a : f ⟶ g) (e : p = f ≫ u) (e₁ : g ≫ 𝟙 Y = g) (e₂ : p = f) :
    (eqToHom e ≫ hcomp a (eqToHom hu)) ≫ eqToHom e₁ = eqToHom e₂ ≫ a := by
  subst hu e₂
  refine cell_ext fun x => ?_
  change (𝟙 _ ≫ (𝟙 _ ≫ cellApp a x)) ≫ 𝟙 _ = 𝟙 _ ≫ cellApp a x
  exact (Category.comp_id _).trans (congrArg (𝟙 _ ≫ ·) (Category.id_comp _))

theorem assoc_conj {A B D : Type*} [Category A] [Category B] [Category D] (S : A ⥤ D) (T : B ⥤ D)
    {a a' : A} {b₀ b₁ b₂ b₃ : B} {d₀ d₁ : D} {u : a ⟶ a'} {c₁ : d₀ ⟶ T.obj b₀} {c₂ : b₀ ⟶ b₁}
    {c₃ : d₀ ⟶ S.obj a} {c₄ : S.obj a ⟶ T.obj b₁} {c₄' : S.obj a' ⟶ T.obj b₂} {gu : b₁ ⟶ b₂}
    (key : c₁ ≫ T.map c₂ = c₃ ≫ c₄) (nat : S.map u ≫ c₄' = c₄ ≫ T.map gu) (v : b₂ ⟶ b₃)
    (z : T.obj b₃ ⟶ d₁) :
    (c₁ ≫ T.map (c₂ ≫ gu ≫ v) ≫ z) ≫ 𝟙 _ = 𝟙 _ ≫ c₃ ≫ S.map u ≫ c₄' ≫ T.map v ≫ z := by
  rw [T.map_comp, T.map_comp, Category.id_comp, Category.comp_id, reassoc_of% nat,
    ← reassoc_of% key]
  simp only [Category.assoc]

theorem assoc_paste {X Y Z T : PrOp.Fam.{w} k} {p q : X ⟶ T} {fg : X ⟶ Z} {gh : Y ⟶ T}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : Z ⟶ T} (hpq : p = q) {a : p ⟶ fg ≫ h}
    {b : fg ⟶ f ≫ g} {c : q ⟶ f ≫ gh} {d : gh ⟶ g ≫ h}
    (key : a ≫ whiskerRight b h =
      eqToHom hpq ≫ c ≫ whiskerLeft f d ≫ eqToHom (Category.assoc f g h).symm)
    (η : f ⟶ f') (η' : g ⟶ g') (η'' : h ⟶ h') :
    (a ≫ hcomp (b ≫ hcomp η η') η'') ≫ eqToHom (Category.assoc f' g' h') =
      eqToHom hpq ≫ c ≫ hcomp η (d ≫ hcomp η' η'') := by
  subst hpq
  refine cell_ext fun x => ?_
  let F := Hom.functor f
  let G := Hom.functor g
  let T := Hom.functor h
  let S := Hom.functor gh
  have k' : cellApp a x ≫ T.map (cellApp b x) =
      (cellApp c x ≫ cellApp d (F.obj x) :
        (Hom.functor p).obj x ⟶ T.obj (G.obj (F.obj x))) := by
    refine (((cellApp_comp a (whiskerRight b h) x).trans
      (congrArg (cellApp a x ≫ ·) (cellApp_whiskerRight b h x))).symm.trans
      (congrArg (fun e => cellApp e x) key)).trans ?_
    exact (Category.id_comp _).trans (congrArg (cellApp c x ≫ ·)
      ((congrArg (· ≫ 𝟙 _) (cellApp_whiskerLeft f d x)).trans (Category.comp_id _)))
  change (cellApp a x ≫ cellApp (hcomp (b ≫ hcomp η η') η'') x) ≫ 𝟙 _ =
    𝟙 _ ≫ cellApp c x ≫ cellApp (hcomp η (d ≫ hcomp η' η'')) x
  rw [cellApp_hcomp', cellApp_hcomp', cellApp_comp, cellApp_comp, cellApp_hcomp', cellApp_hcomp']
  exact assoc_conj S T k' (cellApp_naturality d (cellApp η x)) _ _

instance instCategory : Category V.Frame where
  Hom := Reading
  id F := ⟨𝟙 _, 𝟙 _, eqToHom (Frame.val_id F)⟩
  comp r s := ⟨r.hom ≫ s.hom, r.read ≫ s.read, Frame.comp r.hom s.hom ≫ hcomp r.iso s.iso⟩
  id_comp {F G} r := ext' (Category.id_comp _) (Category.id_comp _) <| by
    rw [Frame.comp_id_left]
    exact eqToHom_comp_hcomp_left (Frame.val_id F) r.iso _ _ _
  comp_id {F G} r := ext' (Category.comp_id _) (Category.comp_id _) <| by
    rw [Frame.comp_id_right]
    exact eqToHom_comp_hcomp_right (Frame.val_id G) r.iso _ _ _
  assoc {F G H K} r s t := ext' (Category.assoc _ _ _) (Category.assoc _ _ _)
    (assoc_paste _ (Frame.comp_assoc r.hom s.hom t.hom) r.iso s.iso t.iso)

@[simp] theorem id_hom (F : V.Frame) : Reading.hom (𝟙 F) = 𝟙 F.fam.1 := rfl

@[simp] theorem id_read (F : V.Frame) : Reading.read (𝟙 F) = 𝟙 F.cats := rfl

@[simp] theorem comp_hom (r : F ⟶ G) (s : G ⟶ H) : (r ≫ s).hom = r.hom ≫ s.hom := rfl

@[simp] theorem comp_read (r : F ⟶ G) (s : G ⟶ H) : (r ≫ s).read = r.read ≫ s.read := rfl

theorem comp_iso (r : F ⟶ G) (s : G ⟶ H) :
    (r ≫ s).iso = Frame.comp r.hom s.hom ≫ hcomp r.iso s.iso := rfl

/-- The isomorphism of readings given by a class of paths. -/
def cell (r r' : F ⟶ G) (c : Path.Homotopic.Quotient r.hom r'.hom) : r.read ⟶ r'.read :=
  Groupoid.inv r.iso ≫ (Frame.val F G).map (X := ⟨r.hom⟩) (Y := ⟨r'.hom⟩) c ≫ r'.iso

theorem iso_comp_cell (r r' : F ⟶ G) (c : Path.Homotopic.Quotient r.hom r'.hom) :
    r.iso ≫ cell r r' c = (Frame.val F G).map (X := ⟨r.hom⟩) (Y := ⟨r'.hom⟩) c ≫ r'.iso := by
  simp [cell]

theorem cell_trans (r r' r'' : F ⟶ G) (c : Path.Homotopic.Quotient r.hom r'.hom)
    (c' : Path.Homotopic.Quotient r'.hom r''.hom) :
    cell r r'' (c.trans c') = cell r r' c ≫ cell r' r'' c' := by
  rw [cell, cell, cell, show (Frame.val F G).map (X := ⟨r.hom⟩) (Y := ⟨r''.hom⟩) (c.trans c') =
    (Frame.val F G).map (X := ⟨r.hom⟩) (Y := ⟨r'.hom⟩) c ≫
      (Frame.val F G).map (X := ⟨r'.hom⟩) (Y := ⟨r''.hom⟩) c' from
    (Frame.val F G).map_comp (X := ⟨r.hom⟩) (Y := ⟨r'.hom⟩) (Z := ⟨r''.hom⟩) c c']
  simp

theorem cell_refl (r : F ⟶ G) : cell r r (.refl _) = 𝟙 r.read := by
  rw [cell, show (Frame.val F G).map (X := ⟨r.hom⟩) (Y := ⟨r.hom⟩)
    (Path.Homotopic.Quotient.refl _) = 𝟙 _ from (Frame.val F G).map_id _]
  simp

theorem cell_congr {r r' s s' : F ⟶ G} (h : r = s) (h' : r' = s')
    (c : Path.Homotopic.Quotient s.hom s'.hom) :
    cell r r' (c.cast (congrArg Reading.hom h) (congrArg Reading.hom h')) =
      eqToHom (congrArg Reading.read h) ≫ cell s s' c ≫
        eqToHom (congrArg Reading.read h').symm := by
  subst h h'
  simp

theorem cell_comp {r r' : F ⟶ G} {s s' : G ⟶ H} (c : Path.Homotopic.Quotient r.hom r'.hom)
    (d : Path.Homotopic.Quotient s.hom s'.hom) :
    cell (r ≫ s) (r' ≫ s') (classComp c d) = hcomp (cell r r' c) (cell s s' d) := by
  rw [← cancel_epi (r ≫ s).iso]
  refine (iso_comp_cell (r ≫ s) (r' ≫ s') (classComp c d)).trans ?_
  rw [comp_iso, comp_iso, Category.assoc, ← hcomp_comp, iso_comp_cell, iso_comp_cell, hcomp_comp]
  exact (reassoc_of% (Frame.comp_natural c d)) _

theorem cell_whiskerLeft (u : F ⟶ G) {r r' : G ⟶ H} (c : Path.Homotopic.Quotient r.hom r'.hom) :
    cell (u ≫ r) (u ≫ r') (classComp (.refl u.hom) c) = whiskerLeft u.read (cell r r' c) := by
  rw [cell_comp, cell_refl]
  rfl

theorem cell_whiskerRight {r r' : F ⟶ G} (c : Path.Homotopic.Quotient r.hom r'.hom) (u : G ⟶ H) :
    cell (r ≫ u) (r' ≫ u) (classComp c (.refl u.hom)) = whiskerRight (cell r r' c) u.read := by
  rw [cell_comp, cell_refl]
  rfl

end Reading

end FamPseudo

end FactorizationHomology.Bridge

end
