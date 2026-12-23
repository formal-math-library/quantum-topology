import Canon.Lemmas.ComplementaryLemmas.ClassifyingStack.Prestack

/-!
# The sheaf glued from a descent datum of torsors

Let `D` be a descent datum of torsors for a family `f i : X i ⟶ S`. Its sections over `T ⟶ S` are
the compatible families of sections over the objects over the `X i` that map to `T`. They form a
sheaf.

## Main definitions

* `ComplementaryLemmas.SheafTorsor.glued D`: the presheaf of the sections of `D` on the objects over `S`.
* `ComplementaryLemmas.SheafTorsor.gluedEquiv`: over an object over `X i` they are those of the torsor
  over `X i`.

## Main results

* `ComplementaryLemmas.SheafTorsor.isSheaf_glued`: the sections of a descent datum form a sheaf.
-/

noncomputable section

universe t w v u

open CategoryTheory Bicategory Opposite CategoryTheory.PresheafOfGroups Pseudofunctor

namespace ComplementaryLemmas.SheafTorsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : (pseudofunctor J 𝒢).DescentData f)

/-- The presheaf of the sections of a descent datum: those over `T` are the compatible families of
sections over the objects over the `X i` that map to `T`. -/
def glued : (Over S)ᵒᵖ ⥤ Type (max t u v w) where
  obj T := {s : ∀ Y : Members f, ((membersFunctor f).obj Y ⟶ T.unop) →
      (torsor (D.obj Y.1)).obj.obj (op Y.2) //
    ∀ ⦃Y Z : Members f⦄ (g : (membersFunctor f).obj Z ⟶ (membersFunctor f).obj Y)
      (c : (membersFunctor f).obj Y ⟶ T.unop), transition D g (s Y c) = s Z (g ≫ c)}
  map k := ↾fun s ↦ ⟨fun Y c ↦ s.1 Y (c ≫ k.unop), fun Y Z g c ↦
    (s.2 g _).trans (congrArg (s.1 Z) (Category.assoc _ _ _).symm)⟩
  map_id T := by
    ext s Y c
    exact congrArg (s.1 Y) (Category.comp_id c)
  map_comp k l := by
    ext s Y c
    exact congrArg (s.1 Y) (Category.assoc c l.unop k.unop).symm

/-- The sections of a descent datum over an object over `X i` are those of the torsor over `X i`. -/
def gluedEquiv (Y : Members f) : (glued D).obj (op ((membersFunctor f).obj Y)) ≃
    (torsor (D.obj Y.1)).obj.obj (op Y.2) where
  toFun s := s.1 Y (𝟙 _)
  invFun x := ⟨fun Z c ↦ transition D c x, fun Z W g c ↦
    (ConcreteCategory.congr_hom (transition_comp D c g) x).symm⟩
  left_inv s := by
    refine Subtype.ext (funext₂ fun Z c ↦ (s.2 c (𝟙 _)).trans ?_)
    change s.1 Z (c ≫ 𝟙 _) = s.1 Z c
    rw [Category.comp_id]
  right_inv x := ConcreteCategory.congr_hom (transition_id D Y.2) x

/-- The restriction of the value of a compatible family. -/
theorem map_glued {T : (Over S)ᵒᵖ} (s : (glued D).obj T) {i : ι} {U V : Over (X i)} (g : V ⟶ U)
    (c : (Over.map (f i)).obj U ⟶ T.unop) :
    (torsor (D.obj i)).obj.map g.op (s.1 ⟨i, U⟩ c) = s.1 ⟨i, V⟩ ((Over.map (f i)).map g ≫ c) := by
  rw [← transition_map_map]
  exact s.2 (Y := ⟨i, U⟩) (Z := ⟨i, V⟩) ((Over.map (f i)).map g) c

/-- The sections of a descent datum form a sheaf. -/
theorem isSheaf_glued : Presieve.IsSheaf (J.over S) (glued D) := by
  intro T K hK y hy
  rw [Presieve.compatible_iff_sieveCompatible] at hy
  let G := membersFunctor f
  have hy' {U V : Over S} (g : V ⟶ U) (k : U ⟶ T) (hk : K k) (k' : V ⟶ T) (hk' : K k')
      (h : g ≫ k = k') (Z : Members f) (c : G.obj Z ⟶ V) :
      (y k' hk').1 Z c = (y k hk).1 Z (c ≫ g) := by
    subst h
    exact congrArg (fun s : (glued D).obj (op V) ↦ s.1 Z c) (hy k g hk)
  have hP (i : ι) : Presieve.IsSheaf (J.over (X i)) (torsor (D.obj i)).obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (torsor (D.obj i)).isSheaf
  have hV (Y : Members f) (c : G.obj Y ⟶ T) :
      (K.pullback c).functorPullback (Over.map (f Y.1)) ∈ (J.over (X Y.1)) Y.2 :=
    Functor.cover_lift (Over.map (f Y.1)) (J.over (X Y.1)) (J.over S)
      ((J.over S).pullback_stable c hK)
  have hz (Y : Members f) (c : G.obj Y ⟶ T) : ∃ t : (torsor (D.obj Y.1)).obj.obj (op Y.2),
      ∀ ⦃U : Over (X Y.1)⦄ (g : U ⟶ Y.2) (hg : K ((Over.map (f Y.1)).map g ≫ c)),
        (torsor (D.obj Y.1)).obj.map g.op t = (y _ hg).1 ⟨Y.1, U⟩ (𝟙 _) := by
    obtain ⟨t, ht, -⟩ := hP Y.1 _ (hV Y c) (fun U g hg ↦ (y _ hg).1 ⟨Y.1, U⟩ (𝟙 _))
      ((Presieve.compatible_iff_sieveCompatible _).2 fun U V g h hg ↦ by
        refine Eq.trans ?_ (map_glued D (y _ hg) h (𝟙 _)).symm
        refine (hy' ((Over.map (f Y.1)).map h) _ hg _ _ (by simp) ⟨Y.1, V⟩ (𝟙 _)).trans ?_
        exact congrArg ((y _ hg).1 ⟨Y.1, V⟩) ((Category.id_comp _).trans (Category.comp_id _).symm))
    exact ⟨t, ht⟩
  choose t ht using hz
  have key {Y Z : Members f} (c : G.obj Y ⟶ T) (e : G.obj Z ⟶ G.obj Y) (k : G.obj Z ⟶ T) (hk : K k)
      (h : e ≫ c = k) : transition D e (t Y c) = (y k hk).1 Z (𝟙 _) := by
    have he : e.left ≫ Y.2.hom ≫ f Y.1 = Z.2.hom ≫ f Z.1 := Over.w e
    let U : Over (X Y.1) := Over.mk (e.left ≫ Y.2.hom)
    let g : U ⟶ Y.2 := Over.homMk e.left
    let a : G.obj Z ⟶ (Over.map (f Y.1)).obj U := Over.homMk (𝟙 Z.2.left) (by simp [U, G, he])
    let b : (Over.map (f Y.1)).obj U ⟶ G.obj Z := Over.homMk (𝟙 Z.2.left) (by simp [U, G, he])
    have ha : a ≫ (Over.map (f Y.1)).map g = e := Over.OverMorphism.ext (Category.id_comp e.left)
    have hb : b ≫ e = (Over.map (f Y.1)).map g := Over.OverMorphism.ext (Category.id_comp e.left)
    have hg : K ((Over.map (f Y.1)).map g ≫ c) := by
      rw [← hb, Category.assoc, h]
      exact K.downward_closed hk b
    have h₁ : transition D ((Over.map (f Y.1)).map g) (t Y c) = (y _ hg).1 ⟨Y.1, U⟩ (𝟙 _) :=
      (ConcreteCategory.congr_hom (transition_map_map D g) _).trans (ht Y c g hg)
    have h₂ : transition D e (t Y c) =
        transition D a (transition D ((Over.map (f Y.1)).map g) (t Y c)) := by
      rw [← ha]
      exact ConcreteCategory.congr_hom (transition_comp D _ a) _
    rw [h₂, h₁]
    refine ((y _ hg).2 (Y := ⟨Y.1, U⟩) a (𝟙 _)).trans (Eq.trans ?_
      (hy' a _ hg k hk (by rw [← h, ← ha, Category.assoc]) Z (𝟙 _)).symm)
    exact congrArg ((y _ hg).1 Z) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hs (Y : Members f) (c : G.obj Y ⟶ T) {x x' : (torsor (D.obj Y.1)).obj.obj (op Y.2)}
      (h : ∀ ⦃U : Over (X Y.1)⦄ (g : U ⟶ Y.2), K ((Over.map (f Y.1)).map g ≫ c) →
        (torsor (D.obj Y.1)).obj.map g.op x = (torsor (D.obj Y.1)).obj.map g.op x') : x = x' :=
    (hP Y.1 _ (hV Y c)).isSeparatedFor.ext h
  refine ⟨⟨t, fun Y Z g c ↦ hs Z (g ≫ c) fun U h hh ↦ ?_⟩, fun U k hk ↦ ?_, fun s hs' ↦ ?_⟩
  · have h₁ : (torsor (D.obj Z.1)).obj.map h.op (transition D g (t Y c)) =
        transition D ((Over.map (f Z.1)).map h ≫ g) (t Y c) :=
      ConcreteCategory.congr_hom (transition_map D g h) _
    rw [h₁]
    exact (key (Z := ⟨Z.1, U⟩) c ((Over.map (f Z.1)).map h ≫ g) _ hh (Category.assoc _ _ _)).trans
      (ht Z (g ≫ c) h hh).symm
  · refine Subtype.ext (funext₂ fun Y c ↦ ?_)
    have h₁ : transition D (𝟙 (G.obj Y)) (t Y (c ≫ k)) = t Y (c ≫ k) :=
      ConcreteCategory.congr_hom (transition_id D Y.2) _
    have h₂ := key (c ≫ k) (𝟙 (G.obj Y)) (c ≫ k) (K.downward_closed hk c) (Category.id_comp _)
    have h₃ := hy' c k hk (c ≫ k) (K.downward_closed hk c) rfl Y (𝟙 _)
    rw [Category.id_comp] at h₃
    exact h₁.symm.trans (h₂.trans h₃)
  · refine Subtype.ext (funext₂ fun Y c ↦ hs Y c fun U g hg ↦ ?_)
    refine (map_glued D s g c).trans (Eq.trans ?_ (ht Y c g hg).symm)
    rw [← hs' _ hg]
    exact congrArg (s.1 ⟨Y.1, U⟩) (Category.id_comp _).symm

end ComplementaryLemmas.SheafTorsor
