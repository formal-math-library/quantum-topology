/-
The coordinates of member by member morphisms of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Reps

/-!
# Member by member morphisms, coordinate by coordinate

* `DiskFunctor.square`, `DiskFunctor.square_paste`: the comparison of a commutative square, and
  the pasting of two squares.
* `FamPseudo.HasProjections`: the projections to the members act by projections.
* `FamPseudo.coordIso`: a member by member morphism acts coordinate by coordinate.
* `FamPseudo.coordIso_comp`: compatibly with composition.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

namespace DiskFunctor

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} (F : DiskFunctor hC P)

/-- The comparison of a commutative square. -/
def square {X Y X' Y' : {D : C // P D}} (a : X.1 ⟶ Y.1) (q : Y.1 ⟶ Y'.1) (p : X.1 ⟶ X'.1)
    (b : X'.1 ⟶ Y'.1) (w : a ≫ q = p ≫ b) :
    (F.map X Y).obj ⟨a⟩ ⋙ (F.map Y Y').obj ⟨q⟩ ≅ (F.map X X').obj ⟨p⟩ ⋙ (F.map X' Y').obj ⟨b⟩ :=
  (F.mapComp a q (a ≫ q) rfl).symm ≪≫ F.mapComp p b (a ≫ q) w.symm

theorem square_app {X Y X' Y' : {D : C // P D}} (a : X.1 ⟶ Y.1) (q : Y.1 ⟶ Y'.1)
    (p : X.1 ⟶ X'.1) (b : X'.1 ⟶ Y'.1) (w : a ≫ q = p ≫ b) (x : F.obj X) :
    (F.square a q p b w).hom.app x =
      (F.mapComp a q (a ≫ q) rfl).inv.app x ≫ (F.mapComp p b (a ≫ q) w.symm).hom.app x :=
  rfl

/-- Two commutative squares side by side. -/
theorem square_paste {X Y Z X' Y' Z' : {D : C // P D}} (a : X.1 ⟶ Y.1) (a' : Y.1 ⟶ Z.1)
    (c : X.1 ⟶ Z.1) (hc : a ≫ a' = c) (b : X'.1 ⟶ Y'.1) (b' : Y'.1 ⟶ Z'.1) (d : X'.1 ⟶ Z'.1)
    (hd : b ≫ b' = d) (p : X.1 ⟶ X'.1) (q : Y.1 ⟶ Y'.1) (r : Z.1 ⟶ Z'.1)
    (w : a ≫ q = p ≫ b) (w' : a' ≫ r = q ≫ b') (w'' : c ≫ r = p ≫ d) (x : F.obj X) :
    ((F.map Z Z').obj ⟨r⟩).map ((F.mapComp a a' c hc).hom.app x) ≫
        (F.square a' r q b' w').hom.app (((F.map X Y).obj ⟨a⟩).obj x) ≫
          ((F.map Y' Z').obj ⟨b'⟩).map ((F.square a q p b w).hom.app x) =
      (F.square c r p d w'').hom.app x ≫
        (F.mapComp b b' d hd).hom.app (((F.map X X').obj ⟨p⟩).obj x) := by
  have h₁ := F.mapComp_assoc a a' r c (a' ≫ r) (c ≫ r) hc rfl rfl
    (by rw [← Category.assoc, hc]) x
  have h₂ := F.mapComp_assoc a q b' (a ≫ q) (a' ≫ r) (c ≫ r) rfl w'.symm
    (by rw [Category.assoc, ← w', ← Category.assoc, hc]) (by rw [← Category.assoc, hc]) x
  have h₃ := F.mapComp_assoc p b b' (a ≫ q) d (c ≫ r) w.symm hd
    (by rw [Category.assoc, ← w', ← Category.assoc, hc]) w''.symm x
  simp only [square_app, Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((F.mapComp c r (c ≫ r) rfl).hom.app x), reassoc_of% h₁,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc, ← reassoc_of% h₂,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  exact h₃

end DiskFunctor

open OperadicNerve

theorem memberwise_comp_inertHom {X : SurfFam.{w}} {A B : Fin X.1 → Surface.{w + 1} false}
    (f : ∀ i, A i ⟶ B i) (i : Fin X.1) :
    memberwise f ≫ inertHom (withMembers X B) i =
      inertHom (withMembers X A) i ≫ Mfld2Op.singleHom (f i) := by
  have h₁ : ∀ l, Fam.Hom.index (memberwise f ≫ inertHom (withMembers X B) i) l =
      Fam.Hom.index (inertHom (withMembers X B) i) l := fun l =>
    (Fam.Hom.index_comp _ _ l).trans (by rw [index_memberwise]; exact Option.bind_some _ _)
  have h₂ : ∀ l, Fam.Hom.index (inertHom (withMembers X A) i ≫ Mfld2Op.singleHom (f i)) l =
      Fam.Hom.index (inertHom (withMembers X B) i) l := fun l => by
    rw [Fam.Hom.index_comp, index_inertHom, index_inertHom]
    dsimp only
    split_ifs
    · exact index_singleHom _ _
    · rfl
  refine hom_ext_slots (funext fun l => (h₁ l).trans (h₂ l).symm) fun l j hF hG => ?_
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = i := by
    by_contra hne
    have h := (h₁ l).symm.trans hF
    rw [index_inertHom] at h
    exact Option.some_ne_none _ (h.symm.trans (if_neg hne))
  rw [slot_comp _ _ (congrFun (index_memberwise f) l) (index_inertHom_self (withMembers X B) l),
    slot_comp _ _ (index_inertHom_self (withMembers X A) l) (index_singleHom _ _),
    slot_memberwise, slot_inertHom,
    slot_inertHom, slot_singleHom]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

namespace FamPseudo

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

/-- A member of a family of unions of planes. -/
abbrev diskMember (X : DiskFam.{w}) (i : Fin X.1.1) : DiskSurf.{w} :=
  ⟨X.1.2 i, X.2 i⟩

/-- The value of the projection to a member. -/
abbrev proj (X : DiskFam.{w}) (i : Fin X.1.1) :
    (V.obj X).total ⥤ (V.value (X.1.2 i) (X.2 i)).carrier :=
  (V.diskFunctor.map X (diskSingle (diskMember X i))).obj ⟨inertHom X.1 i⟩ ⋙
    V.eval (diskMember X i)

/-- The projections to the members act by projections. -/
def HasProjections : Prop :=
  ∀ (X : DiskFam.{w}) (i : Fin X.1.1), Nonempty (V.proj X i ≅ Pi.eval (V.obj X).cat i)

variable {V} (hV : V.HasProjections)

/-- A choice of the isomorphism with the projection. -/
def projIso (X : DiskFam.{w}) (i : Fin X.1.1) : V.proj X i ≅ Pi.eval (V.obj X).cat i :=
  (hV X i).some

variable {X : SurfFam.{w}} {A B C : Fin X.1 → Surface.{w + 1} false}
  (hA : ∀ i, (A i).IsDiskUnion false) (hB : ∀ i, (B i).IsDiskUnion false)
  (hC : ∀ i, (C i).IsDiskUnion false)

/-- A member by member family of unions of planes. -/
abbrev diskFam : DiskFam.{w} :=
  ⟨withMembers X A, hA⟩

variable (f : ∀ i, A i ⟶ B i) (i : Fin X.1)

/-- The comparison square of a member by member morphism and the projections to a member. -/
abbrev coordSquare :
    (V.diskFunctor.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩ ⋙
        (V.diskFunctor.map (diskFam hB) (diskSingle ⟨B i, hB i⟩)).obj
          ⟨inertHom (withMembers X B) i⟩ ≅
      (V.diskFunctor.map (diskFam hA) (diskSingle ⟨A i, hA i⟩)).obj
          ⟨inertHom (withMembers X A) i⟩ ⋙
        (V.diskFunctor.map (diskSingle ⟨A i, hA i⟩) (diskSingle ⟨B i, hB i⟩)).obj
          ⟨Mfld2Op.singleHom (f i)⟩ :=
  V.diskFunctor.square (X := diskFam hA) (Y := diskFam hB) (X' := diskSingle ⟨A i, hA i⟩)
    (Y' := diskSingle ⟨B i, hB i⟩) (memberwise f) (inertHom (withMembers X B) i)
    (inertHom (withMembers X A) i) (Mfld2Op.singleHom (f i)) (memberwise_comp_inertHom f i)

/-- A coordinate of a member by member morphism. -/
def coordIso (x : (V.obj (diskFam hA)).total) :
    ((V.diskFunctor.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩).obj x i ≅
      ((V.surfaceMap ⟨A i, hA i⟩ ⟨B i, hB i⟩).obj ⟨f i⟩).obj (x i) :=
  ((projIso hV (diskFam hB) i).app _).symm ≪≫
    (V.eval ⟨B i, hB i⟩).mapIso ((coordSquare hA hB f i).app x) ≪≫
    eqToIso (congrArg (fun y => (V.eval ⟨B i, hB i⟩).obj
      (((V.diskFunctor.map (diskSingle ⟨A i, hA i⟩) (diskSingle ⟨B i, hB i⟩)).obj
        ⟨Mfld2Op.singleHom (f i)⟩).obj y)) (V.eval_diag_obj ⟨A i, hA i⟩ _).symm) ≪≫
    ((V.surfaceMap ⟨A i, hA i⟩ ⟨B i, hB i⟩).obj ⟨f i⟩).mapIso ((projIso hV (diskFam hA) i).app x)

/-- The coordinates of member by member morphisms are natural. -/
theorem coordIso_natural {x y : (V.obj (diskFam hA)).total} (u : x ⟶ y) :
    ((V.diskFunctor.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩).map u i ≫
        (coordIso hV hA hB f i y).hom =
      (coordIso hV hA hB f i x).hom ≫
        ((V.surfaceMap ⟨A i, hA i⟩ ⟨B i, hB i⟩).obj ⟨f i⟩).map (u i) := by
  have h₁ := (projIso hV (diskFam hB) i).inv.naturality
    (((V.diskFunctor.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩).map u)
  have h₂ := map_square (V.eval ⟨B i, hB i⟩) ((coordSquare (V := V) hA hB f i).hom.naturality u)
  have h₃ := V.map_diag_eval ((V.diskFunctor.map (diskSingle ⟨A i, hA i⟩)
      (diskSingle ⟨B i, hB i⟩)).obj ⟨Mfld2Op.singleHom (f i)⟩ ⋙ V.eval ⟨B i, hB i⟩)
    (((V.diskFunctor.map (diskFam hA) (diskSingle ⟨A i, hA i⟩)).obj
      ⟨inertHom (withMembers X A) i⟩).map u)
  have h₄ := map_square ((V.surfaceMap ⟨A i, hA i⟩ ⟨B i, hB i⟩).obj ⟨f i⟩)
    ((projIso hV (diskFam hA) i).hom.naturality u)
  exact chain₄ h₁ h₂ h₃.symm h₄
where
  chain₄ {D : Type _} [Category D] {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : D} {p : a₀ ⟶ b₀}
      {q₁ : a₁ ⟶ b₁} {q₂ : a₂ ⟶ b₂} {q₃ : a₃ ⟶ b₃} {q₄ : a₄ ⟶ b₄} {l₁ : a₀ ⟶ a₁}
      {l₂ : a₁ ⟶ a₂} {l₃ : a₂ ⟶ a₃} {l₄ : a₃ ⟶ a₄} {r₁ : b₀ ⟶ b₁} {r₂ : b₁ ⟶ b₂}
      {r₃ : b₂ ⟶ b₃} {r₄ : b₃ ⟶ b₄} (h₁ : p ≫ r₁ = l₁ ≫ q₁) (h₂ : q₁ ≫ r₂ = l₂ ≫ q₂)
      (h₃ : q₂ ≫ r₃ = l₃ ≫ q₃) (h₄ : q₃ ≫ r₄ = l₄ ≫ q₄) :
      p ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ = (l₁ ≫ l₂ ≫ l₃ ≫ l₄) ≫ q₄ := by
    rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
    simp only [Category.assoc]

/-- The coordinates of member by member morphisms are compatible with composition. -/
theorem coordIso_comp (g : ∀ i, B i ⟶ C i) (h : ∀ i, A i ⟶ C i) (w : ∀ i, f i ≫ g i = h i)
    (hw : memberwise f ≫ memberwise g = memberwise h) (x : (V.obj (diskFam hA)).total) :
    (V.diskFunctor.mapComp (D := diskFam hA) (D' := diskFam hB) (D'' := diskFam hC)
        (memberwise f) (memberwise g) (memberwise h) hw).hom.app x i ≫
      (coordIso hV hB hC g i
        (((V.diskFunctor.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩).obj x)).hom ≫
      ((V.surfaceMap ⟨B i, hB i⟩ ⟨C i, hC i⟩).obj ⟨g i⟩).map (coordIso hV hA hB f i x).hom =
    (coordIso hV hA hC h i x).hom ≫
      (V.surfaceComp (K := ⟨A i, hA i⟩) (K' := ⟨B i, hB i⟩) (K'' := ⟨C i, hC i⟩)
        (f i) (g i) (h i) (w i)).hom.app (x i) := by
  let D := V.diskFunctor
  let y := ((D.map (diskFam hA) (diskFam hB)).obj ⟨memberwise f⟩).obj x
  let px := ((D.map (diskFam hA) (diskSingle ⟨A i, hA i⟩)).obj
    ⟨inertHom (withMembers X A) i⟩).obj x
  let c := (D.mapComp (D := diskFam hA) (D' := diskFam hB) (D'' := diskFam hC)
        (memberwise f) (memberwise g) (memberwise h) hw).hom.app x
  let c₁ := D.mapComp (D := diskSingle ⟨A i, hA i⟩) (D' := diskSingle ⟨B i, hB i⟩)
        (D'' := diskSingle ⟨C i, hC i⟩) (Mfld2Op.singleHom (f i)) (Mfld2Op.singleHom (g i))
        (Mfld2Op.singleHom (h i)) (singleHom_comp_eq (w i))
  let Gg := (D.map (diskSingle ⟨B i, hB i⟩) (diskSingle ⟨C i, hC i⟩)).obj
        ⟨Mfld2Op.singleHom (g i)⟩
  have hπ := (projIso hV (diskFam hC) i).inv.naturality c
  have hpaste := congrArg (V.eval ⟨C i, hC i⟩).map (D.square_paste (X := diskFam hA)
    (Y := diskFam hB) (Z := diskFam hC) (X' := diskSingle ⟨A i, hA i⟩)
    (Y' := diskSingle ⟨B i, hB i⟩) (Z' := diskSingle ⟨C i, hC i⟩)
    (memberwise f) (memberwise g) (memberwise h) hw (Mfld2Op.singleHom (f i))
    (Mfld2Op.singleHom (g i)) (Mfld2Op.singleHom (h i)) (singleHom_comp_eq (w i))
    (inertHom (withMembers X A) i) (inertHom (withMembers X B) i) (inertHom (withMembers X C) i)
    (memberwise_comp_inertHom f i) (memberwise_comp_inertHom g i) (memberwise_comp_inertHom h i) x)
  have hdiag := V.map_diag_eval (Gg ⋙ V.eval ⟨C i, hC i⟩)
    ((coordSquare (V := V) hA hB f i).hom.app x)
  have hscomp := (V.surfaceComp (K := ⟨A i, hA i⟩) (K' := ⟨B i, hB i⟩) (K'' := ⟨C i, hC i⟩)
        (f i) (g i) (h i) (w i)).hom.naturality ((projIso hV (diskFam hA) i).hom.app x)
  have hc₁ := eq_natural_map c₁.hom (V.eval ⟨C i, hC i⟩) (V.eval_diag_obj ⟨A i, hA i⟩ px).symm
  exact coord_paste (V.surfaceMap ⟨B i, hB i⟩ ⟨C i, hC i⟩ |>.obj ⟨g i⟩)
    ((projIso hV (diskFam hB) i).app y) hπ hpaste hdiag
    (V.surfaceComp_app (K := ⟨A i, hA i⟩) (K' := ⟨B i, hB i⟩) (K'' := ⟨C i, hC i⟩)
        (f i) (g i) (h i) (w i) _) hscomp hc₁ (eB := congrArg (fun y => (V.eval ⟨B i, hB i⟩).obj
      (((D.map (diskSingle ⟨A i, hA i⟩) (diskSingle ⟨B i, hB i⟩)).obj
        ⟨Mfld2Op.singleHom (f i)⟩).obj y)) (V.eval_diag_obj ⟨A i, hA i⟩ px).symm)
where
  coord_paste {Q T : Type _} [Category Q] [Category T] (S : Q ⥤ T) {b₀ b₁ : Q} (πB : b₀ ≅ b₁)
      {cD kq kr : Q} {a₀ a₁ d₀ d₁ d₂ e₀ e₁ g₁ g₂ k₀ : T}
      {p : a₀ ⟶ a₁} {πC : a₁ ⟶ d₁} {πC' : a₀ ⟶ d₀} {rc : d₀ ⟶ d₁}
      {sg : d₁ ⟶ d₂} {E : d₂ ⟶ S.obj b₀} {sf : b₀ ⟶ cD} {eB : cD = kq} {SA' : kq ⟶ kr}
      {sh : d₀ ⟶ e₀} {Cp : e₀ ⟶ e₁} {Eh : e₀ ⟶ g₁} {ShA : g₁ ⟶ k₀} {scx : k₀ ⟶ S.obj kr}
      {scy : g₁ ⟶ S.obj kq} {cd : g₁ ⟶ g₂} {Gu : d₂ ⟶ e₁}
      {e' : e₁ = S.obj cD} {e₂ : e₁ = g₂} {e₃ : g₂ = S.obj kq}
      (h₁ : p ≫ πC = πC' ≫ rc) (h₂ : rc ≫ sg ≫ Gu = sh ≫ Cp)
      (h₃ : E ≫ S.map sf = Gu ≫ eqToHom e') (h₅ : scy = cd ≫ eqToHom e₃)
      (h₄ : ShA ≫ scx = scy ≫ S.map SA') (h₆ : Eh ≫ cd = Cp ≫ eqToHom e₂) :
      p ≫ (πC ≫ sg ≫ E ≫ S.map πB.hom) ≫ S.map (πB.inv ≫ sf ≫ eqToHom eB ≫ SA') =
        (πC' ≫ sh ≫ Eh ≫ ShA) ≫ scx := by
    subst h₅
    simp only [Functor.map_comp, Category.assoc, eqToHom_map]
    rw [← S.map_comp_assoc πB.hom, Iso.hom_inv_id, S.map_id, Category.id_comp,
      reassoc_of% h₁, reassoc_of% h₃, reassoc_of% h₂, h₄, Category.assoc, reassoc_of% h₆,
      eqToHom_trans_assoc, eqToHom_trans_assoc]

end FamPseudo

end FactorizationHomology.Bridge

end
