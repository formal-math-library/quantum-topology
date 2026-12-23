import Canon.InfinityCat.Collage.Proofs.ConeSpace
import Canon.Lemmas.Quasicategory.ExactCube
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Cone spaces commute with sequential colimits

A simplex of a cone space consists of finitely many maps out of finite simplicial sets into the
values of the presheaf, subject to finitely many equations.  So the cone space of the colimit of a
sequence of presheaves is the colimit of the cone spaces, and a finite diagram in it comes from a
stage.

## Main results

* `CoherentNerve.Collage.isColimitConeCocone`.
* `CoherentNerve.Collage.exists_lift_stage`.
-/

universe v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Limits SSet

namespace CoherentNerve.Collage

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The natural numbers form a filtered category in the cardinal sense. -/
private theorem isCardinalFiltered_nat : IsCardinalFiltered ℕ Cardinal.aleph0.{v} :=
  (isCardinalFiltered_aleph0_iff.{v} ℕ).2 inferInstance

attribute [local instance] isCardinalFiltered_nat

/-- The mapping objects of a finite simplicial thickening are finite. -/
instance finite_sHom_simplicialThickening {J : Type v} [LinearOrder J] [Finite J]
    (i j : SimplicialThickening J) : SSet.Finite (sHom i j : SSet.{v}) := by
  have : (nerve (Set J)).Finite := SSet.ExactCube.finite_nerve (Set J)
  have hthin : Quiver.IsThin (i ⟶ j) := fun p q =>
    ⟨fun f g => InducedCategory.Hom.ext (Subsingleton.elim _ _)⟩
  let F : (i ⟶ j) ⥤ Set J :=
    { obj := fun p => p.I
      map := fun f => f.1 }
  have : Mono (nerveMap F) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro s s' h
    refine nerve.ext_of_isThin (funext fun q => ?_)
    exact SimplicialThickening.hom_ext _ _ _ _ fun t =>
      Iff.of_eq (congrArg (fun x : (nerve (Set J)).obj n => t ∈ x.obj q) h)
  exact SSet.finite_of_mono (nerveMap F)

instance finite_simplicialThickening {J : Type v} [LinearOrder J] [Finite J] :
    Finite (SimplicialThickening J) :=
  Finite.of_equiv J ⟨SimplicialThickening.mk, SimplicialThickening.as, fun _ => rfl, fun _ => rfl⟩

variable {E : Type u} [Category.{v} E]

/-- The simplicial functor of collages of a map of presheaves on the same category. -/
noncomputable abbrev collageMap {M M' : Eᵒᵖ ⥤ SSet.{v}} (φ : M ⟶ M') :
    EnrichedFunctor SSet.{v} (Collage M) (Collage M') :=
  mapFunctor (𝟭 E) (show M ⟶ (𝟭 E).op ⋙ M' from φ)

theorem collageMap_obj_recast {M L : Eᵒᵖ ⥤ SSet.{v}} (φ : M ⟶ L) (X : Collage L) :
    (collageMap φ).obj (recast X) = X :=
  match X with
  | base _ => rfl
  | tip => rfl

theorem collageMap_obj_injective {M L : Eᵒᵖ ⥤ SSet.{v}} (φ : M ⟶ L) {A B : Collage M}
    (h : (collageMap φ).obj A = (collageMap φ).obj B) : A = B := by
  rcases A with a | _ <;> rcases B with b | _
  · injection h with h
    exact congrArg base h
  · exact absurd h (fun h => by injection h)
  · exact absurd h (fun h => by injection h)
  · rfl

theorem collageMap_map_base {M L : Eᵒᵖ ⥤ SSet.{v}} (φ : M ⟶ L) {a b : E}
    {e : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    ((collageMap φ).map (base a) (base b)).app e f = f :=
  constSimplex_base (M := L) f e

variable {M : ℕ ⥤ Eᵒᵖ ⥤ SSet.{v}} {c : Cocone M}

/-- A family of maps into a mapping object of the collage of the colimit comes from every late
stage. -/
theorem exists_hom_stage (hc : IsColimit c) (X Y : Collage c.pt) {K : SSet.{v}} [K.Finite]
    (f : K ⟶ homObj c.pt X Y) :
    ∃ m, ∀ l, m ≤ l → ∃ g : K ⟶ homObj (M.obj l) (recast X) (recast Y), ∀ e w,
      (⟨_, _, ((collageMap (c.ι.app l)).map _ _).app e (g.app e w)⟩ :
          Σ P Q : Collage c.pt, (sHom P Q).obj e) = ⟨X, Y, f.app e w⟩ := by
  rcases X with a | _ <;> rcases Y with b | _
  · exact ⟨0, fun l _ => ⟨f, fun e w => congrArg
      (fun g => (⟨base a, base b, g⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e))
        (collageMap_map_base (c.ι.app l) (f.app e w))⟩⟩
  · obtain ⟨m, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit.{v} (κ := Cardinal.aleph0)
      (isColimitOfPreserves ((evaluation _ _).obj (op a)) hc) f
    refine ⟨m, fun l hl => ⟨g ≫ (M.map (homOfLE hl)).app (op a), fun e w => ?_⟩⟩
    refine congrArg (fun g => (⟨base a, tip, g⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e)) ?_
    have h := congrArg (fun g : K ⟶ c.pt.obj (op a) => g.app e w) hg
    refine Eq.trans ?_ h
    exact congrArg (fun φ : M.obj m ⟶ c.pt => (φ.app (op a)).app e (g.app e w))
      (c.w (homOfLE hl))
  · exact ⟨0, fun l _ => ⟨f, fun e w => PEmpty.elim (f.app e w)⟩⟩
  · exact ⟨0, fun l _ => ⟨f, fun _ _ => rfl⟩⟩

/-- Two families of maps into a mapping object of a stage with the same image in the colimit agree
at every late stage. -/
theorem exists_eq_stage (hc : IsColimit c) {m : ℕ} (A B : Collage (M.obj m)) {K : SSet.{v}}
    [K.Finite] (a b : K ⟶ homObj (M.obj m) A B)
    (h : a ≫ (collageMap (c.ι.app m)).map A B = b ≫ (collageMap (c.ι.app m)).map A B) :
    ∃ k, ∀ l (hml : m ≤ l), k ≤ l → a ≫ (collageMap (M.map (homOfLE hml))).map A B =
      b ≫ (collageMap (M.map (homOfLE hml))).map A B := by
  rcases A with x | _ <;> rcases B with y | _
  · refine ⟨0, fun l hml _ => ?_⟩
    obtain rfl : a = b := by
      ext e w
      have := congrArg (fun g : K ⟶ homObj c.pt (base x) (base y) => g.app e w) h
      exact (collageMap_map_base (c.ι.app m) (a.app e w)).symm.trans
        (this.trans (collageMap_map_base (c.ι.app m) (b.app e w)))
    rfl
  · obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit'.{v} (κ := Cardinal.aleph0)
      (isColimitOfPreserves ((evaluation _ _).obj (op x)) hc) a b h
    refine ⟨k, fun l hml hkl => ?_⟩
    have e : M.map (homOfLE hml) = M.map u ≫ M.map (homOfLE hkl) := by
      rw [← M.map_comp]
      rfl
    have := hu =≫ (M.map (homOfLE hkl)).app (op x)
    show a ≫ (M.map (homOfLE hml)).app (op x) = b ≫ (M.map (homOfLE hml)).app (op x)
    rw [e]
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
  · exact ⟨0, fun l _ _ => by ext e w; exact PEmpty.elim (a.app e w)⟩
  · exact ⟨0, fun l _ _ => by ext e w; rfl⟩

variable (M) in
/-- The cone spaces of a sequence of presheaves. -/
noncomputable def coneDiagram : ℕ ⥤ SSet.{max u v} where
  obj m := coneSpace (M.obj m)
  map f := coneMap (𝟭 E) (M.map f)
  map_id m := by
    ext d σ
    refine Subtype.ext (Subtype.ext ((coneMap_val _ _ σ).trans ?_))
    let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
      (Collage (M.obj m)) := σ.1.1
    show S.comp SSet (collageMap (M.map (𝟙 m))) = S
    refine enrichedFunctor_ext_of_sigma fun i j e w => ?_
    have key : ∀ {X Y : Collage (M.obj m)} (f : (homObj (M.obj m) X Y).obj e),
        (⟨_, _, ((collageMap (M.map (𝟙 m))).map X Y).app e f⟩ :
          Σ P Q : Collage (M.obj m), (sHom P Q).obj e) = ⟨X, Y, f⟩ := by
      rintro (a | _) (b | _) f
      · exact congrArg (fun g => (⟨base a, base b, g⟩ :
          Σ P Q : Collage (M.obj m), (sHom P Q).obj e)) (collageMap_map_base _ f)
      · refine congrArg (fun g => (⟨base a, tip, g⟩ :
          Σ P Q : Collage (M.obj m), (sHom P Q).obj e)) ?_
        exact congrArg (fun φ : M.obj m ⟶ M.obj m => (φ.app (op a)).app e f) (M.map_id m)
      · exact PEmpty.elim f
      · rfl
    exact key ((S.map i j).app e w)
  map_comp {m m' m''} f g :=
    (coneMap_comp (𝟭 E) (show M.obj m ⟶ (𝟭 E).op ⋙ M.obj m' from M.map f) (𝟭 E)
      (show M.obj m' ⟶ (𝟭 E).op ⋙ M.obj m'' from M.map g) (𝟭 E) rfl (M.map (f ≫ g))
      fun a => heq_of_eq (congrArg (fun φ : M.obj m ⟶ M.obj m'' => φ.app (op a))
        (M.map_comp f g).symm)).symm

variable (c) in
/-- The cone spaces of a sequence of presheaves over the cone space of a cocone. -/
noncomputable def coneCocone : Cocone (coneDiagram M) where
  pt := coneSpace c.pt
  ι :=
    { app := fun m => coneMap (𝟭 E) (c.ι.app m)
      naturality := fun m m' f =>
        (coneMap_comp (𝟭 E) (show M.obj m ⟶ (𝟭 E).op ⋙ M.obj m' from M.map f) (𝟭 E)
          (show M.obj m' ⟶ (𝟭 E).op ⋙ c.pt from c.ι.app m') (𝟭 E) rfl (c.ι.app m)
          fun a => heq_of_eq (congrArg (fun φ : M.obj m ⟶ c.pt => φ.app (op a)) (c.w f))).trans
            (Category.comp_id _).symm }

/-- Every cone with coefficients in the colimit comes from a stage. -/
theorem exists_simplex_stage (hc : IsColimit c) {d : SimplexCategoryᵒᵖ}
    (σ : (coneSpace c.pt : SSet.{max u v}).obj d) :
    ∃ (m : ℕ) (τ : (coneSpace (M.obj m) : SSet.{max u v}).obj d),
      (coneMap (𝟭 E) (c.ι.app m)).app d τ = σ := by
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage c.pt) := σ.1.1
  have : Fintype (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1)))) := Fintype.ofFinite _
  choose m₁ hm₁ using fun i j => exists_hom_stage hc (S.obj i) (S.obj j) (S.map i j)
  let N := Finset.univ.sup fun p : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))) ×
    SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))) => m₁ p.1 p.2
  have hN : ∀ i j, m₁ i j ≤ N := fun i j => Finset.le_sup (f := fun p => m₁ p.1 p.2)
    (Finset.mem_univ (i, j))
  choose g hg using fun i j => hm₁ i j N (hN i j)
  let ψ := collageMap (c.ι.app N)
  -- the sources and targets of the simplices
  have hobj : ∀ i, ψ.obj (recast (S.obj i)) = S.obj i := fun i => collageMap_obj_recast _ _
  have hid : ∀ i, ∃ k, ∀ l (hNl : N ≤ l), k ≤ l →
      (eId SSet i ≫ g i i) ≫ (collageMap (M.map (homOfLE hNl))).map _ _ =
        eId SSet (recast (S.obj i) : Collage (M.obj N)) ≫
          (collageMap (M.map (homOfLE hNl))).map _ _ := fun i => by
    refine exists_eq_stage hc _ _ _ _ ?_
    rw [Category.assoc, ψ.map_id]
    ext e u
    refine eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Eq.trans (hg i i e _)
      (?_ : (⟨S.obj i, S.obj i, (S.map i i).app e ((eId SSet i).app e u)⟩ :
        Σ P Q : Collage c.pt, (sHom P Q).obj e) = _))).2)).2
    refine (congrArg (fun q => (⟨S.obj i, S.obj i, q⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e))
      (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ homObj c.pt (S.obj i) (S.obj i) => φ.app e u)
        (S.map_id i))).trans ?_
    exact congrArg (fun X : Collage c.pt =>
      (⟨X, X, (eId SSet X).app e u⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e)) (hobj i).symm
  have hcomp : ∀ i j k, ∃ q, ∀ l (hNl : N ≤ l), q ≤ l →
      (eComp SSet i j k ≫ g i k) ≫ (collageMap (M.map (homOfLE hNl))).map _ _ =
        ((g i j ⊗ₘ g j k) ≫ eComp SSet (recast (S.obj i) : Collage (M.obj N)) _ _) ≫
          (collageMap (M.map (homOfLE hNl))).map _ _ := fun i j k => by
    refine exists_eq_stage hc _ _ _ _ ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg ((g i j ⊗ₘ g j k) ≫ ·) (ψ.map_comp _ _ _)).trans
        (Category.assoc _ _ _).symm)).symm
    rw [Category.assoc]
    ext e ⟨s, t⟩
    refine eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Eq.trans (hg i k e _)
      (?_ : (⟨S.obj i, S.obj k, (S.map i k).app e ((eComp SSet i j k).app e (s, t))⟩ :
        Σ P Q : Collage c.pt, (sHom P Q).obj e) = _))).2)).2
    refine (congrArg (fun q => (⟨S.obj i, S.obj k, q⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e))
      (congrArg (fun φ => (φ : (sHom i j ⊗ sHom j k : SSet.{v}) ⟶
        homObj c.pt (S.obj i) (S.obj k)).app e (s, t)) (S.map_comp i j k))).trans ?_
    have comp : ∀ {P Q R P' Q' R' : Collage c.pt} (_ : Q = Q') {x : (sHom P Q).obj e}
        {y : (sHom Q R).obj e} {x' : (sHom P' Q').obj e} {y' : (sHom Q' R').obj e}
        (_ : (⟨P, Q, x⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e) = ⟨P', Q', x'⟩)
        (_ : (⟨Q, R, y⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e) = ⟨Q', R', y'⟩),
        (⟨P, R, (sHomComp P Q R).app e (x, y)⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e) =
          ⟨P', R', (sHomComp P' Q' R').app e (x', y')⟩ := by
      rintro P Q R P' Q' R' rfl x y x' y' hx hy
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
      obtain ⟨-, hy⟩ := Sigma.mk.inj hy
      obtain ⟨-, hx⟩ := Sigma.mk.inj (eq_of_heq hx)
      obtain ⟨rfl, hy⟩ := Sigma.mk.inj (eq_of_heq hy)
      obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy
      rfl
    exact comp (hobj j).symm (hg i j e s).symm (hg j k e t).symm
  choose k₁ hk₁ using hid
  choose k₂ hk₂ using hcomp
  let l := N ⊔ (Finset.univ.sup k₁) ⊔ Finset.univ.sup
    fun p : _ × _ × _ => k₂ p.1 p.2.1 p.2.2
  have hNl : N ≤ l := le_sup_left.trans le_sup_left
  have hl₁ : ∀ i, k₁ i ≤ l := fun i =>
    ((Finset.le_sup (Finset.mem_univ i)).trans le_sup_right).trans le_sup_left
  have hl₂ : ∀ i j k, k₂ i j k ≤ l := fun i j k =>
    (Finset.le_sup (f := fun p : _ × _ × _ => k₂ p.1 p.2.1 p.2.2)
      (Finset.mem_univ (i, j, k))).trans le_sup_right
  let φ := collageMap (M.map (homOfLE hNl))
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
      (Collage (M.obj l)) :=
    { obj := fun i => φ.obj (recast (S.obj i))
      map := fun i j => g i j ≫ φ.map _ _
      map_id := fun i => (Category.assoc _ _ _).symm.trans
        ((hk₁ i l hNl (hl₁ i)).trans (φ.map_id _))
      map_comp := fun i j k => by
        rw [← Category.assoc, hk₂ i j k l hNl (hl₂ i j k), Category.assoc, φ.map_comp,
          tensorHom_comp_tensorHom_assoc] }
  refine ⟨l, ⟨⟨T, ?_⟩, fun i => ?_⟩, ?_⟩
  · refine (eq_ofNerve_zero _).trans (congrArg ((ofNerve _).app (op ⦋0⦌))
      (congrArg nerveEquiv.symm ?_))
    exact congrArg (fun X => φ.obj (recast X)) (tip_of_vertex σ.1)
  · exact (isBase_mapFunctor (𝟭 E)
      (show M.obj N ⟶ (𝟭 E).op ⋙ M.obj l from M.map (homOfLE hNl)) _).2 ((isBase_recast _).2 (σ.2 i))
  refine Subtype.ext (Subtype.ext ((coneMap_val _ _ _).trans ?_))
  show T.comp SSet (collageMap (c.ι.app l)) = S
  refine enrichedFunctor_ext_of_sigma fun i j e w => ?_
  exact (sigma_mapFunctor_comp (𝟭 E) (show M.obj N ⟶ (𝟭 E).op ⋙ M.obj l from M.map (homOfLE hNl))
    (𝟭 E) (show M.obj l ⟶ (𝟭 E).op ⋙ c.pt from c.ι.app l) (𝟭 E) rfl (c.ι.app N)
    (fun a => heq_of_eq (congrArg (fun φ : M.obj N ⟶ c.pt => φ.app (op a)) (c.w (homOfLE hNl))))
    ((g i j).app e w)).trans (hg i j e w)

/-- Two cones at a stage with the same image in the colimit agree at a later stage. -/
theorem exists_simplex_eq_stage (hc : IsColimit c) {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (σ τ : (coneSpace (M.obj m) : SSet.{max u v}).obj d)
    (h : (coneMap (𝟭 E) (c.ι.app m)).app d σ = (coneMap (𝟭 E) (c.ι.app m)).app d τ) :
    ∃ (l : ℕ) (f : m ⟶ l), ((coneDiagram M).map f).app d σ = ((coneDiagram M).map f).app d τ := by
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage (M.obj m)) := σ.1.1
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage (M.obj m)) := τ.1.1
  have : Fintype (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1)))) := Fintype.ofFinite _
  let ψ := collageMap (c.ι.app m)
  have hST : S.comp SSet ψ = T.comp SSet ψ :=
    (coneMap_val _ _ σ).symm.trans ((congrArg (fun x => x.1.1) h).trans (coneMap_val _ _ τ))
  have hobj : ∀ i, S.obj i = T.obj i := fun i => collageMap_obj_injective (c.ι.app m)
    (congrArg (fun F : EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage c.pt) => F.obj i) hST)
  have hk : ∀ i j, ∃ k, ∀ l (hml : m ≤ l), k ≤ l → ∀ e w,
      (⟨_, _, ((collageMap (M.map (homOfLE hml))).map _ _).app e ((S.map i j).app e w)⟩ :
          Σ P Q : Collage (M.obj l), (sHom P Q).obj e) =
        ⟨_, _, ((collageMap (M.map (homOfLE hml))).map _ _).app e ((T.map i j).app e w)⟩ := by
    intro i j
    have hψ : ∀ e w, (⟨_, _, (ψ.map _ _).app e ((S.map i j).app e w)⟩ :
          Σ P Q : Collage c.pt, (sHom P Q).obj e) = ⟨_, _, (ψ.map _ _).app e ((T.map i j).app e w)⟩ :=
      fun e w => congrArg (fun F : EnrichedFunctor SSet.{v} (SimplicialThickening
        (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage c.pt) =>
          (⟨F.obj i, F.obj j, (F.map i j).app e w⟩ : Σ P Q : Collage c.pt, (sHom P Q).obj e)) hST
    revert hψ
    generalize T.map i j = b
    generalize S.map i j = a
    revert a b
    generalize hA : S.obj i = A, hB : S.obj j = B, hA' : T.obj i = A', hB' : T.obj j = B'
    obtain rfl : A' = A := by rw [← hA, ← hA', hobj]
    obtain rfl : B' = B := by rw [← hB, ← hB', hobj]
    intro b a hψ
    obtain ⟨k, hk⟩ := exists_eq_stage hc A' B' a b (by
      ext e w
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (hψ e w)).2)).2)
    refine ⟨k, fun l hml hkl e w => ?_⟩
    exact congrArg (fun g : (sHom i j : SSet.{v}) ⟶ homObj (M.obj l) _ _ =>
      (⟨_, _, g.app e w⟩ : Σ P Q : Collage (M.obj l), (sHom P Q).obj e)) (hk l hml hkl)
  choose k hk using hk
  let l := m ⊔ Finset.univ.sup fun p : _ × _ => k p.1 p.2
  have hml : m ≤ l := le_sup_left
  refine ⟨l, homOfLE hml, Subtype.ext (Subtype.ext ?_)⟩
  refine (coneMap_val _ _ σ).trans (Eq.trans ?_ (coneMap_val _ _ τ).symm)
  show S.comp SSet (collageMap (M.map (homOfLE hml))) =
    T.comp SSet (collageMap (M.map (homOfLE hml)))
  exact enrichedFunctor_ext_of_sigma fun i j e w => hk i j l hml
    ((Finset.le_sup (f := fun p : _ × _ => k p.1 p.2) (Finset.mem_univ (i, j))).trans le_sup_right)
    e w

/-- The cone space of a colimit of a sequence of presheaves is the colimit of the cone spaces. -/
noncomputable def isColimitConeCocone (hc : IsColimit c) : IsColimit (coneCocone c) :=
  evaluationJointlyReflectsColimits _ fun d =>
    Types.FilteredColimit.isColimitOf' _ _
      (fun σ => by
        obtain ⟨m, τ, hτ⟩ := exists_simplex_stage hc σ
        exact ⟨m, τ, hτ.symm⟩)
      fun _ σ τ h => exists_simplex_eq_stage hc σ τ h

/-- A finite diagram in the cone space of a colimit comes from a stage. -/
theorem exists_lift_stage (hc : IsColimit c) {K : SSet.{max u v}} [K.Finite]
    (s : K ⟶ coneSpace c.pt) :
    ∃ (m : ℕ) (t : K ⟶ coneSpace (M.obj m)), t ≫ coneMap (𝟭 E) (c.ι.app m) = s :=
  IsCardinalPresentable.exists_hom_of_isColimit.{max u v} (κ := Cardinal.aleph0)
    (isColimitConeCocone hc) s

end CoherentNerve.Collage
