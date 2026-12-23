/-
The presheaf on schemes of a presheaf on schemes over a base.
-/
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Yoneda

/-!
# The total presheaf of a presheaf over a base

A presheaf `F` on schemes over `T` gives the presheaf `S ↦ Σ (p : S → T), F(p)` on schemes, with
its projection to `T`. If `F` is a Zariski sheaf, so is the total presheaf; if the total presheaf
is representable, so is `F`.
-/

noncomputable section

universe w u

open CategoryTheory Opposite

namespace AlgebraicGeometry.RepresentableLocal

variable {T : Scheme.{u}}

/-- Two restrictions in succession are one restriction, recognised on the underlying maps. -/
theorem map_map_eq (F : (Over T)ᵒᵖ ⥤ Type w) {X Y Z : Over T} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z)
    (h : a.left ≫ b.left = c.left) (t : F.obj (op Z)) :
    F.map a.op (F.map b.op t) = F.map c.op t := by
  rw [← Functor.map_comp_apply, ← op_comp, show a ≫ b = c from Over.OverMorphism.ext h]

variable (F : (Over T)ᵒᵖ ⥤ Type u)

/-- Two sections of the total presheaf agree if their maps to `T` do and their components match. -/
theorem sigma_ext {S : Scheme.{u}} {a b : Σ p : S ⟶ T, F.obj (op (Over.mk p))} (h : a.1 = b.1)
    (h' : F.map (Over.homMk (U := Over.mk a.1) (V := Over.mk b.1) (𝟙 S) (by simp [h])).op b.2 =
      a.2) : a = b := by
  obtain ⟨p, x⟩ := a
  obtain ⟨q, y⟩ := b
  obtain rfl : p = q := h
  have e : (Over.homMk (U := Over.mk p) (V := Over.mk p) (𝟙 S) (by simp)) = 𝟙 _ := by ext; rfl
  simp only [e, op_id, CategoryTheory.Functor.map_id_apply] at h'
  rw [h']

/-- The presheaf `S ↦ Σ (p : S → T), F(p)`. -/
def total : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj S := Σ p : S.unop ⟶ T, F.obj (op (Over.mk p))
  map {S S'} h := ↾fun a ↦ ⟨h.unop ≫ a.1,
    F.map (Over.homMk (U := Over.mk (h.unop ≫ a.1)) (V := Over.mk a.1) h.unop rfl).op a.2⟩
  map_id S := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p, x⟩
    exact sigma_ext F (a := ⟨(𝟙 S.unop) ≫ p, _⟩) (b := ⟨p, x⟩) (Category.id_comp p) rfl
  map_comp {S S' S''} h h' := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p, x⟩
    refine sigma_ext F (a := ⟨(h'.unop ≫ h.unop) ≫ p, _⟩) (b := ⟨h'.unop ≫ h.unop ≫ p, _⟩)
      (Category.assoc _ _ _) ?_
    exact ((congrArg _ (map_map_eq F _ _ (Over.homMk (U := Over.mk (h'.unop ≫ h.unop ≫ p))
      (V := Over.mk p) (h'.unop ≫ h.unop) (Category.assoc _ _ _)) rfl x)).trans
      (map_map_eq F _ _ _ (by simp) x))

/-- The projection of the total presheaf to `T`. -/
def totalProj : total F ⟶ yoneda.obj T where
  app _ := ↾fun a ↦ a.1

variable {F}

/-- The restriction of a section. -/
theorem total_map_fst {S S' : Scheme.{u}} (h : S' ⟶ S) (a : (total F).obj (op S)) :
    ((total F).map h.op a).1 = h ≫ a.1 := rfl

/-- Equal sections of the total presheaf have the same restriction along a map over `T`. -/
theorem map_snd_eq_of_eq {S : Scheme.{u}} {a b : Σ p : S ⟶ T, F.obj (op (Over.mk p))} (h : a = b)
    (Y : Over T) (k : Y.left ⟶ S) (ha : k ≫ a.1 = Y.hom) (hb : k ≫ b.1 = Y.hom) :
    F.map (Over.homMk (U := Y) (V := Over.mk a.1) k ha).op a.2 =
      F.map (Over.homMk (U := Y) (V := Over.mk b.1) k hb).op b.2 := by
  subst h; rfl

/-- A scheme representing the total presheaf represents `F` through the universal map to `T`. -/
def representableByOfTotal {V : Scheme.{u}} (r : (total F).RepresentableBy V) :
    F.RepresentableBy (Over.mk (r.homEquiv (𝟙 V)).1) where
  homEquiv {Y} :=
    { toFun := fun g ↦ F.map g.op (r.homEquiv (𝟙 V)).2
      invFun := fun s ↦ Over.homMk (r.homEquiv.symm (⟨Y.hom, s⟩ : (total F).obj (op Y.left)))
        (congrArg Sigma.fst ((r.homEquiv_eq _).symm.trans (r.homEquiv.apply_symm_apply _)))
      left_inv := fun g ↦ by
        refine Over.OverMorphism.ext (r.homEquiv.symm_apply_eq.mpr ?_)
        refine Eq.trans (sigma_ext F (Over.w g) ?_).symm (r.homEquiv_eq g.left).symm
        exact map_map_eq F _ g _ (Category.id_comp _) _
      right_inv := fun s ↦ by
        have h := (r.homEquiv_eq _).symm.trans
          (r.homEquiv.apply_symm_apply (⟨Y.hom, s⟩ : (total F).obj (op Y.left)))
        refine Eq.trans ?_ ((map_snd_eq_of_eq h Y (𝟙 _)
          ((Category.id_comp _).trans (congrArg Sigma.fst h)) (Category.id_comp _)).trans ?_)
        · exact (map_map_eq F _ _ _ (Category.id_comp _) _).symm
        · rw [show Over.homMk (U := Y) (V := Over.mk Y.hom) (𝟙 Y.left)
            (Category.id_comp _) = 𝟙 Y from rfl, op_id]
          exact ConcreteCategory.congr_hom (F.map_id _) s }
  homEquiv_comp g g' := by
    change F.map (g ≫ g').op _ = F.map g.op (F.map g'.op _)
    rw [← Functor.map_comp_apply, op_comp]

/-- The map classifying a section is the one classifying its value in the total presheaf. -/
theorem representableByOfTotal_homEquiv_symm_left {V : Scheme.{u}}
    (r : (total F).RepresentableBy V) {Y : Over T} (s : F.obj (op Y)) :
    ((representableByOfTotal r).homEquiv.symm s).left =
      r.homEquiv.symm (⟨Y.hom, s⟩ : (total F).obj (op Y.left)) := rfl

/-- The total presheaf of a sheaf is a sheaf. -/
theorem isSheaf_total (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) :
    Presieve.IsSheaf Scheme.zariskiTopology (total F) := by
  intro S R hR x hx
  have hT : Presieve.IsSheafFor (yoneda.obj T) R.arrows :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ R hR
  let x₁ : Presieve.FamilyOfElements (yoneda.obj T) R.arrows :=
    fun Y f hf ↦ (totalProj F).app _ (x f hf)
  have hx₁ : x₁.Compatible := Presieve.FamilyOfElements.Compatible.map (totalProj F) hx
  obtain ⟨p, hp, -⟩ := hT x₁ hx₁
  have hp' {Y : Scheme.{u}} (f : Y ⟶ S) (hf : R f) : (x f hf).1 = f ≫ p := (hp f hf).symm
  let R' : Sieve (Over.mk p) := (Sieve.overEquiv (Over.mk p)).symm R
  have hR' : R' ∈ (Scheme.zariskiTopology.over T) (Over.mk p) :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hR
  let x₂ : Presieve.FamilyOfElements F R'.arrows := fun Y f hf ↦
    F.map (Over.homMk (U := Y) (V := Over.mk (x f.left hf).1) (𝟙 Y.left)
      ((Category.id_comp _).trans ((hp' _ hf).trans (Over.w f)))).op (x f.left hf).2
  have key {Y Z : Over T} (f : Y ⟶ Over.mk p) (hf : R' f) (g : Z ⟶ Y) :
      F.map g.op (x₂ f hf) = x₂ (g ≫ f) (R'.downward_closed hf g) := by
    have h := (Presieve.compatible_iff_sieveCompatible x).mp hx f.left g.left hf
    simp only [x₂]
    have h₂ : x (g ≫ f).left (R'.downward_closed hf g) = (total F).map g.left.op (x f.left hf) := h
    have e : ∀ (a b : (total F).obj (op Z.left)) (hab : a = b) (ha : a.1 = Z.hom)
        (hb : b.1 = Z.hom), F.map (Over.homMk (U := Z) (V := Over.mk a.1) (𝟙 Z.left)
          (by simp [ha])).op a.2 =
        F.map (Over.homMk (U := Z) (V := Over.mk b.1) (𝟙 Z.left) (by simp [hb])).op b.2 := by
      rintro a b rfl _ _; rfl
    rw [e _ _ h₂ ((hp' _ _).trans (Over.w (g ≫ f)))
      (by rw [← h₂]; exact (hp' _ _).trans (Over.w (g ≫ f)))]
    refine (map_map_eq F g _ (Over.homMk (U := Z) (V := Over.mk (x f.left hf).1) g.left ?_)
      (Category.comp_id _) _).trans (map_map_eq F _ _ _ (Category.id_comp _) _).symm
    exact (congrArg (g.left ≫ ·) ((hp' _ hf).trans (Over.w f))).trans (Over.w g)
  have hx₂ : x₂.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ by
    rw [key, key]
    have e : ∀ (a b : Z ⟶ Over.mk p) (ha : R' a) (hb : R' b), a = b → x₂ a ha = x₂ b hb := by
      rintro a b _ _ rfl; rfl
    exact e _ _ _ _ w
  obtain ⟨s, hs, hsu⟩ := hF R' hR' x₂ hx₂
  refine ⟨⟨p, s⟩, fun Y f hf ↦ ?_, fun b hb ↦ ?_⟩
  · refine sigma_ext F (hp' f hf).symm ?_
    have := hs (Over.homMk (U := Over.mk (f ≫ p)) (V := Over.mk p) f rfl) hf
    exact this.symm
  · obtain ⟨q, t⟩ := b
    obtain rfl : q = p := hT.isSeparatedFor x₁ q p (fun Y f hf ↦ by
      have := congrArg Sigma.fst (hb f hf)
      exact this) hp
    refine congrArg (Sigma.mk q) (hsu t fun Y f hf ↦ ?_)
    simp only [x₂]
    have e : ∀ (a : (total F).obj (op Y.left)) (hab : (total F).map f.left.op ⟨q, t⟩ = a)
        (ha : a.1 = Y.hom), F.map f.op t = F.map (Over.homMk (U := Y) (V := Over.mk a.1) (𝟙 Y.left)
          (by simp [ha])).op a.2 := by
      rintro a rfl _
      exact (map_map_eq F _ _ f (Category.id_comp _) t).symm
    exact e _ (hb f.left hf) ((hp' _ hf).trans (Over.w f))

end AlgebraicGeometry.RepresentableLocal
