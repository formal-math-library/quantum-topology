/-
The bicategory of strings of a simplicial category that is read in a bicategory.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringBicategory

/-!
# The bicategory of strings and readings

When the strings of a diagram of 2-categories are read as the 1-morphisms of a bicategory, the
bicategory of strings has the same categories of 1-morphisms, with composition.

## Main results

* `FurtherProofs.CatC.StringReading.nonempty_transfer`
* `FurtherProofs.CatC.nonempty_transfer_comap`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Simplicial Opposite Bicategory
open FusionFieldTheory FusionFieldTheory.Dualizable BraidedDualizability.BrTensModel.Universe

universe w v u' u

noncomputable section

namespace FurtherProofs.CatC

section

variable {B : Type*} [Bicategory B] {a b c : B}

/-- Horizontal composites of composites. -/
private theorem whisker_comp {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    (η ▷ g ≫ f' ◁ θ) ≫ η' ▷ g' ≫ f'' ◁ θ' = (η ≫ η') ▷ g ≫ f'' ◁ (θ ≫ θ') := by
  simp [whisker_exchange_assoc]

variable {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃] {F : A₁ ⥤ (a ⟶ b)}
  {G : A₂ ⥤ (b ⟶ c)} {H : A₃ ⥤ (a ⟶ c)} {f₀ f₁ f₀' f₁' : A₁} {g₀ g₁ g₀' g₁' : A₂}
  {h₀ h₁ h₀' h₁' : A₃}

/-- Comparisons of composites between isomorphic objects. -/
private def conj (α : f₀ ≅ f₁) (β : g₀ ≅ g₁) (γ : h₀ ≅ h₁)
    (κ : F.obj f₀ ≫ G.obj g₀ ≅ H.obj h₀) : F.obj f₁ ≫ G.obj g₁ ≅ H.obj h₁ :=
  (whiskerRightIso (F.mapIso α).symm _ ≪≫ whiskerLeftIso _ (G.mapIso β).symm) ≪≫ κ ≪≫ H.mapIso γ

/-- They are natural. -/
private theorem conj_natural {α : f₀ ≅ f₁} {β : g₀ ≅ g₁} {γ : h₀ ≅ h₁}
    {κ : F.obj f₀ ≫ G.obj g₀ ≅ H.obj h₀} {α' : f₀' ≅ f₁'} {β' : g₀' ≅ g₁'} {γ' : h₀' ≅ h₁'}
    {κ' : F.obj f₀' ≫ G.obj g₀' ≅ H.obj h₀'} {u : f₀ ⟶ f₀'} {v : g₀ ⟶ g₀'} {w : h₀ ⟶ h₀'}
    (hκ : (F.map u ▷ G.obj g₀ ≫ F.obj f₀' ◁ G.map v) ≫ κ'.hom = κ.hom ≫ H.map w) {φ : f₁ ⟶ f₁'}
    {ψ : g₁ ⟶ g₁'} {χ : h₁ ⟶ h₁'} (hφ : u ≫ α'.hom = α.hom ≫ φ) (hψ : v ≫ β'.hom = β.hom ≫ ψ)
    (hχ : w ≫ γ'.hom = γ.hom ≫ χ) :
    (F.map φ ▷ G.obj g₁ ≫ F.obj f₁' ◁ G.map ψ) ≫ (conj α' β' γ' κ').hom =
      (conj α β γ κ).hom ≫ H.map χ := by
  have h1 : φ ≫ α'.inv = α.inv ≫ u := by
    rw [Iso.comp_inv_eq, Category.assoc, hφ, Iso.inv_hom_id_assoc]
  have h2 : ψ ≫ β'.inv = β.inv ≫ v := by
    rw [Iso.comp_inv_eq, Category.assoc, hψ, Iso.inv_hom_id_assoc]
  calc _ = ((F.map φ ▷ G.obj g₁ ≫ F.obj f₁' ◁ G.map ψ) ≫ F.map α'.inv ▷ G.obj g₁' ≫
        F.obj f₀' ◁ G.map β'.inv) ≫ κ'.hom ≫ H.map γ'.hom := by simp [conj]
    _ = ((F.map α.inv ▷ G.obj g₁ ≫ F.obj f₀ ◁ G.map β.inv) ≫ F.map u ▷ G.obj g₀ ≫
        F.obj f₀' ◁ G.map v) ≫ κ'.hom ≫ H.map γ'.hom := by
      rw [whisker_comp, whisker_comp, ← F.map_comp, ← G.map_comp, h1, h2, F.map_comp, G.map_comp]
    _ = (F.map α.inv ▷ G.obj g₁ ≫ F.obj f₀ ◁ G.map β.inv) ≫ κ.hom ≫ H.map (w ≫ γ'.hom) := by
      simp only [Category.assoc, reassoc_of% hκ, H.map_comp]
    _ = _ := by simp [conj, hχ]

end

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m : SegalGamma}

/-- A 1-morphism of the bicategory of strings as a string. -/
private def toStrings (x y : StringBicat Q m) : (x ⟶ y) ⥤ Strings (C := (Functor.curry.obj Q).obj m)
    ![(Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj x,
      (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj y] :=
  ObjectProperty.lift _
    { obj := fun f => (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m).obj f.val
      map := fun φ => (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m).map φ
      map_id := fun f => (Images.eval _ m).map_id f.val
      map_comp := fun φ ψ => (Images.eval _ m).map_comp φ ψ } fun f => Fin.forall_fin_two.2
    ⟨congrArg (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj f.source,
      congrArg (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj f.target⟩

/-- The 1-morphisms are all the strings with given ends. -/
private theorem isEquivalence_toStrings (x y : StringBicat Q m) :
    (toStrings x y).IsEquivalence where
  faithful := ⟨fun {f g φ ψ} h => (Images.eval _ m).map_injective (congrArg (fun s => s.hom) h)⟩
  full := ⟨fun {f g} φ => by
    obtain ⟨ψ, hψ⟩ := (Images.eval _ m).map_surjective (X := f.val) (Y := g.val) φ.hom
    exact ⟨ψ, ObjectProperty.hom_ext _ hψ⟩⟩
  essSurj := ⟨fun s => by
    obtain ⟨f, hf⟩ := Images.eval_surjective (F := (Functor.curry.obj Q).flip.obj (op ⦋1⦌)) s.obj
    have h (i : Fin 2) := (congrArg (stringVertex _ (a := ⦋1⦌) i).obj hf).trans (s.property i)
    exact ⟨⟨f, Images.eval_injective (h 0), Images.eval_injective (h 1)⟩,
      ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (eqToIso hf)⟩⟩⟩

variable {x y z : StringBicat Q m}

/-- A triangle as a string of length two. -/
private def toTriangle {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (V : Triangle f.val g.val h.val) :
    Strings (C := (Functor.curry.obj Q).obj m)
      ![(Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj x,
        (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj y,
        (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj z] :=
  ⟨(Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋2⦌)) m).obj V.val, by
    have h (i : Fin 3) {u : Simplices Q 0 m} (h : (vertex i).obj V.val = u) :=
      congrArg (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj h
    intro i
    match i with
    | 0 =>
      exact h 0 ((Triangle.vertex_val V.val _ 0).symm.trans ((vertex_eq V.fst 0).trans f.source))
    | 1 =>
      exact h 1 ((Triangle.vertex_val V.val _ 1).symm.trans ((vertex_eq V.fst 1).trans f.target))
    | 2 =>
      exact h 2 ((Triangle.vertex_val V.val _ 1).symm.trans ((vertex_eq V.snd 1).trans g.target))⟩

/-- A side of a triangle as a string. -/
private def sideIso {s t : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} (h : s = t) {V : Simplices Q 2 m}
    {f : x ⟶ y} (e : (face t).obj V ≅ f.val) (hσ) :
    (⟨(Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m).obj ((face s).obj V), hσ⟩ :
      Strings (C := (Functor.curry.obj Q).obj m)
        ![(Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj x,
          (Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj y]) ≅
      (toStrings x y).obj f :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m).mapIso
      (eqToIso (Triangle.face_eq h V) ≪≫ e))

/-- The sides of triangles are natural. -/
private theorem sideIso_natural {s t : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} (h : s = t)
    {V V' : Simplices Q 2 m} {f f' : x ⟶ y} {e : (face t).obj V ≅ f.val}
    {e' : (face t).obj V' ≅ f'.val} {w : V ⟶ V'} {φ : f ⟶ f'}
    (hw : (face t).map w ≫ e'.hom = e.hom ≫ φ) (hσ hσ') :
    ObjectProperty.homMk ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m).map
      ((face s).map w)) ≫ (sideIso h e' hσ').hom =
        (sideIso h e hσ).hom ≫ (toStrings x y).map φ := by
  subst h
  refine ObjectProperty.hom_ext _ ?_
  let ev := Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋1⦌)) m
  change ev.map ((face s).map w) ≫ ev.map (eqToHom rfl ≫ e'.hom) =
    ev.map (eqToHom rfl ≫ e.hom) ≫ ev.map (show f.val ⟶ f'.val from φ)
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, ← ev.map_comp, hw]
  exact ev.map_comp _ _

/-- The bicategory of strings has the categories of 1-morphisms of a bicategory in which the strings
are read, with composition. -/
theorem StringReading.nonempty_transfer {B : Type u'} [Bicategory.{w, v} B]
    {p : Q.obj (m, op ⦋0⦌) → B} (R : StringReading ((Functor.curry.obj Q).obj m) p) :
    Nonempty (HomTransfer (fun x : StringBicat Q m => x) fun x =>
      p ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj x)) := by
  have h₀ : SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.mkOfLe 0 1 (show (0 : Fin 3) ≤ 1 by decide) :=
    SimplexCategory.Hom.ext_one_left _ _
  have h₁ : SimplexCategory.δ (0 : Fin 3) =
      SimplexCategory.mkOfLe 1 2 (show (1 : Fin 3) ≤ 2 by decide) :=
    SimplexCategory.Hom.ext_one_left _ _
  have h₂ : SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.mkOfLe 0 2 (show (0 : Fin 3) ≤ 2 by decide) :=
    SimplexCategory.Hom.ext_one_left _ _
  let F (x y : StringBicat Q m) := toStrings x y ⋙ R.functor _ _
  let κ {x y z : StringBicat Q m} (f : x ⟶ y) (g : y ⟶ z) :
      (F x y).obj f ≫ (F y z).obj g ≅ (F x z).obj (f ≫ g) :=
    conj (F := R.functor _ _) (G := R.functor _ _) (H := R.functor _ _)
      (sideIso h₀ (StringBicat.triangle f g).fst _) (sideIso h₁ (StringBicat.triangle f g).snd _)
      (sideIso h₂ (StringBicat.triangle f g).long _)
      (R.compIso (toTriangle (StringBicat.triangle f g)))
  have hκ {x y z : StringBicat Q m} {f f' : x ⟶ y} {g g' : y ⟶ z} (φ : f ⟶ f') (ψ : g ⟶ g') :
      ((F x y).map φ ▷ (F y z).obj g ≫ (F x y).obj f' ◁ (F y z).map ψ) ≫ (κ f' g').hom =
        (κ f g).hom ≫
          (F x z).map ((StringBicat.triangle f g).map (StringBicat.triangle f' g') φ ψ) := by
    obtain ⟨w, hw, hw'⟩ := (StringBicat.triangle f g).exists_lift (StringBicat.triangle f' g') φ ψ
    have hw'' := Triangle.map_eq w hw hw' (r := (StringBicat.triangle f g).long.inv ≫ side₀₂.map w ≫
      (StringBicat.triangle f' g').long.hom) (by simp)
    exact conj_natural (F := R.functor _ _) (G := R.functor _ _) (H := R.functor _ _)
      (R.natural (t := toTriangle (StringBicat.triangle f g))
      (t' := toTriangle (StringBicat.triangle f' g')) (ObjectProperty.homMk
        ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋2⦌)) m).map w)))
      (sideIso_natural h₀ hw _ _) (sideIso_natural h₁ hw' _ _) (sideIso_natural h₂
        (by rw [hw'', Iso.hom_inv_id_assoc]) _ _)
  have hF (x y : StringBicat Q m) : (F x y).IsEquivalence :=
    have := isEquivalence_toStrings x y
    have := R.isEquivalence ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj x)
      ((Images.eval ((Functor.curry.obj Q).flip.obj (op ⦋0⦌)) m).obj y)
    inferInstanceAs (toStrings x y ⋙ R.functor _ _).IsEquivalence
  exact ⟨{
    equiv x y := (F x y).asEquivalence
    compIso f g := κ f g
    idIso x :=
      let e := (F x x).objObjPreimageIso (𝟙 _)
      e.symm ≪≫ (F x x).mapIso (λ_ _).symm ≪≫ (κ _ _).symm ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _
    compIso_natural_left {x y z f f'} φ g := by
      have := hκ φ (𝟙 g)
      rw [(F y z).map_id, whiskerLeft_id, Category.comp_id] at this
      exact this
    compIso_natural_right {x y z} f {g g'} ψ := by
      have := hκ (𝟙 f) ψ
      rw [(F x y).map_id, id_whiskerRight, Category.id_comp] at this
      exact this }⟩

/-- Bicategories whose categories of 1-morphisms are those of a third one have the same. -/
theorem nonempty_transfer_comap {κ : Type} {T : Type*} [Bicategory T] {S : Type*} [Bicategory S]
    {B : Type*} [Bicategory B] {q : κ → T} {s : κ → S} {p : κ → B} (Φ : HomTransfer q p)
    (Ψ : HomTransfer s p) : Nonempty (HomTransfer q s) := by
  let F (i j : κ) := (Φ.equiv i j).trans (Ψ.equiv i j).symm
  let ε {i j : κ} (f : q i ⟶ q j) :
      (Ψ.equiv i j).functor.obj ((F i j).functor.obj f) ≅ (Φ.equiv i j).functor.obj f :=
    (Ψ.equiv i j).counitIso.app ((Φ.equiv i j).functor.obj f)
  let c {i j l : κ} (f : q i ⟶ q j) (g : q j ⟶ q l) :
      (F i j).functor.obj f ≫ (F j l).functor.obj g ≅ (F i l).functor.obj (f ≫ g) :=
    (Ψ.equiv i l).functor.preimageIso ((Ψ.compIso _ _).symm ≪≫ whiskerRightIso (ε f) _ ≪≫
      whiskerLeftIso _ (ε g) ≪≫ Φ.compIso f g ≪≫ (ε (f ≫ g)).symm)
  exact ⟨{
    equiv := F
    compIso := c
    idIso i := (Ψ.equiv i i).functor.preimageIso
      ((Ψ.idIso i).symm ≪≫ Φ.idIso i ≪≫ (ε (𝟙 (q i))).symm)
    compIso_natural_left {i j l f f'} φ g := by
      refine (Ψ.equiv i l).functor.map_injective ?_
      have h1 := Ψ.compIso_natural_left ((F i j).functor.map φ) ((F j l).functor.obj g)
      have h2 := Φ.compIso_natural_left φ g
      have h3 : (Ψ.equiv i j).functor.map ((F i j).functor.map φ) ≫ (ε f').hom =
          (ε f).hom ≫ (Φ.equiv i j).functor.map φ :=
        (Ψ.equiv i j).counitIso.hom.naturality ((Φ.equiv i j).functor.map φ)
      have h4 : (Φ.equiv i l).functor.map (φ ▷ g) ≫ (ε (f' ≫ g)).inv = (ε (f ≫ g)).inv ≫
          (Ψ.equiv i l).functor.map ((F i l).functor.map (φ ▷ g)) :=
        (Ψ.equiv i l).counitIso.inv.naturality ((Φ.equiv i l).functor.map (φ ▷ g))
      simp only [c, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
        Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
      rw [← h4, ← reassoc_of% h2, ← cancel_epi (Ψ.compIso _ _).hom, ← reassoc_of% h1,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h3]
      simp [whisker_exchange_assoc]
    compIso_natural_right {i j l} f {g g'} ψ := by
      refine (Ψ.equiv i l).functor.map_injective ?_
      have h1 := Ψ.compIso_natural_right ((F i j).functor.obj f) ((F j l).functor.map ψ)
      have h2 := Φ.compIso_natural_right f ψ
      have h3 : (Ψ.equiv j l).functor.map ((F j l).functor.map ψ) ≫ (ε g').hom =
          (ε g).hom ≫ (Φ.equiv j l).functor.map ψ :=
        (Ψ.equiv j l).counitIso.hom.naturality ((Φ.equiv j l).functor.map ψ)
      have h4 : (Φ.equiv i l).functor.map (f ◁ ψ) ≫ (ε (f ≫ g')).inv = (ε (f ≫ g)).inv ≫
          (Ψ.equiv i l).functor.map ((F i l).functor.map (f ◁ ψ)) :=
        (Ψ.equiv i l).counitIso.inv.naturality ((Φ.equiv i l).functor.map (f ◁ ψ))
      simp only [c, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
        Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
      rw [← h4, ← reassoc_of% h2, ← cancel_epi (Ψ.compIso _ _).hom, ← reassoc_of% h1,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
        ← whiskerLeft_comp_assoc, h3]
      simp }⟩

end FurtherProofs.CatC
