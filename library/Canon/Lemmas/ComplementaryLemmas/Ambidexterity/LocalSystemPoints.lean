import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Cocycle
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.LocalSystemFibre
import Canon.Lemmas.HigherCat.Discrete

/-!
# Local systems on discrete spaces

Let `C` be a quasicategory.  A local system in `C` on a discrete space is the family of its values
at the points, and so is a diagram of such local systems.  Hence 2-morphisms between families of
local systems on a discrete space are equal if their pullbacks to all points are, and there is at
most one 2-morphism between two families of local systems on the empty space.

## Main definitions and results

* `LocalSystemFibre.glueFibre`: the diagram of local systems on a discrete space with given values.
* `LocalSystemFibre.eq_of_whiskerRight_points`: pullbacks to the points determine 2-morphisms.
* `LocalSystemFibre.subsingleton_hom_of_isEmpty`: local systems on the empty space.
-/

universe w v u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve SSet.LocalSystemCat

namespace ComplementaryLemmas.LocalSystemFibre

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatLocalSystemPoints (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

section Glue

variable {K : SSet.{u}} {S : Type u}

/-- An isomorphism of simplicial sets is injective on simplices. -/
theorem hom_app_injective {L : SSet.{u}} (e : K ≅ L) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (e.hom.app n) :=
  (e.app n).toEquiv.injective

/-- All vertices of a simplex of a discrete simplicial set agree. -/
theorem map_vertex_eq (e : K ≅ HigherCat.discrete.obj S) {n : SimplexCategoryᵒᵖ} (k : K.obj n)
    (ψ ψ' : ⦋0⦌ ⟶ n.unop) : K.map ψ.op k = K.map ψ'.op k :=
  hom_app_injective e _ ((HigherCat.discrete_app_map e.hom ψ.op k).trans
    (HigherCat.discrete_app_map e.hom ψ'.op k).symm)

/-- Every simplex of a discrete simplicial set is a degeneracy of its first vertex. -/
theorem map_const_vertex (e : K ≅ HigherCat.discrete.obj S) {n : SimplexCategoryᵒᵖ}
    (k : K.obj n) : K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op k) = k :=
  hom_app_injective e _ ((HigherCat.discrete_app_map e.hom
    (SimplexCategory.const n.unop ⦋0⦌ 0).op _).trans
      (HigherCat.discrete_app_map e.hom (SimplexCategory.const ⦋0⦌ n.unop 0).op k))

/-- A transfer takes equal families to equal simplices. -/
theorem sigma_map_congr {D : Type u} [Category.{v} D] [SimplicialCategory D] {ι : Type w}
    {m : ι → D} {m' y y' : D} (T : BottomTransfer m m') (hy : y = y') {d : SimplexCategoryᵒᵖ}
    (s : ∀ i, (sHom (m i) y).obj d) (s' : ∀ i, (sHom (m i) y').obj d)
    (h : ∀ i, (⟨m i, y, s i⟩ : Σ A B : D, (sHom A B).obj d) = ⟨m i, y', s' i⟩) :
    (⟨m', y, T.map s⟩ : Σ A B : D, (sHom A B).obj d) = ⟨m', y', T.map s'⟩ := by
  subst hy
  obtain rfl : s = s' := funext fun i => by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h i
  rfl

variable {C : QCat.{u + 1}} {x t : kanComplexNerve.{u} _⦋0⦌}
  (ht : IsTerminal (kanComplexNerveObj t)) (e : kanComplexNerveObj x ≅ HigherCat.discrete.obj S)

/-- Families of maps out of a terminal Kan complex, indexed by the vertices of a discrete one,
give maps out of the latter. -/
noncomputable def pairing (C : QCat.{u + 1}) (ht : IsTerminal (kanComplexNerveObj t))
    (e : kanComplexNerveObj x ≅ HigherCat.discrete.obj S) :
    BottomTransfer (fun _ : (kanComplexNerveObj x) _⦋0⦌ => space C t) (space C x) where
  map {y d} s :=
    { app := fun n f => ↾fun k => (s ((kanComplexNerveObj x).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op k.down)).app n f ⟨(ht.from _).app n k.down⟩
      naturality := fun {n n'} φ f => by
        ext ⟨k⟩
        have hk : (kanComplexNerveObj x).map (SimplexCategory.const ⦋0⦌ n'.unop 0).op
            ((kanComplexNerveObj x).map φ k) =
              (kanComplexNerveObj x).map (SimplexCategory.const ⦋0⦌ n.unop 0).op k := by
          rw [← Functor.map_comp_apply]
          exact map_vertex_eq e k (SimplexCategory.const ⦋0⦌ n'.unop 0 ≫ φ.unop) _
        change (s ((kanComplexNerveObj x).map (SimplexCategory.const ⦋0⦌ n'.unop 0).op
          ((kanComplexNerveObj x).map φ k))).app n' _
            ⟨(ht.from _).app n' ((kanComplexNerveObj x).map φ k)⟩ = _
        rw [hk, NatTrans.naturality_apply]
        exact ConcreteCategory.congr_hom ((s _).naturality φ f) ⟨(ht.from _).app n k⟩ }
  map_map _ _ := rfl
  map_sComp _ _ := rfl

/-- A map out of a discrete Kan complex is the family of its values at the vertices. -/
theorem pairing_precomp {y : Spaces C} {d : SimplexCategoryᵒᵖ} (w : (sHom (space C x) y).obj d) :
    ((pairing C ht e).map fun i =>
      (BottomTransfer.precomp (spaceMap (t := t) (SSet.const i) C)).map fun _ => w) = w := by
  refine Functor.functorHom_ext fun n f => ?_
  ext ⟨k⟩
  exact congrArg (fun k => w.app n f ⟨k⟩) (map_const_vertex e k)

/-- A simplicial functor with a discrete bottom is glued from its restrictions to the vertices. -/
theorem functor_pairing {J : Type (u + 1)} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{u + 1} (SimplicialThickening J) (Spaces C)} {τ : J →o Fin 2}
    (H : BottomTransfer.IsBottomed (fun _ : PUnit.{1} => space C x) ⟨⟩ (fun _ => σ) τ)
    {i₀ : (kanComplexNerveObj x) _⦋0⦌}
    (H' : BottomTransfer.IsBottomed (fun _ : (kanComplexNerveObj x) _⦋0⦌ => space C t) i₀
      (fun i => (BottomTransfer.precomp (spaceMap (t := t) (SSet.const i) C)).functor H) τ) :
    (pairing C ht e).functor H' = σ := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d v => ?_
  have hab : τ a ≤ τ b :=
    τ.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))
  refine ((pairing C ht e).functor_sigma H' a b hab v).trans ?_
  rcases Fin.exists_fin_two.1 ⟨τ b, rfl⟩ with hb | hb
  · have ha : τ a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le _)
    exact ((pairing C ht e).sigma_bottomApp_zero ha hb _ _ _).trans (H.bot ⟨⟩ a b d v ha hb).symm
  · rcases Fin.exists_fin_two.1 ⟨τ a, rfl⟩ with ha | ha
    · refine ((pairing C ht e).sigma_bottomApp_zero_one ha hb _ _ _).trans ?_
      have h : ∀ i : (kanComplexNerveObj x) _⦋0⦌, (⟨_, _,
          (((BottomTransfer.precomp (spaceMap (t := t) (SSet.const i) C)).functor H).map
            ⟨a⟩ ⟨b⟩).app d v⟩ : Σ A B : Spaces C, (sHom A B).obj d) = ⟨space C t, _,
              (BottomTransfer.precomp (spaceMap (SSet.const i) C)).map
                fun _ => H.leg ha hb v ⟨⟩⟩ :=
        fun i => ((BottomTransfer.precomp _).functor_sigma H a b hab v).trans
          ((BottomTransfer.precomp _).sigma_bottomApp_zero_one ha hb _ _ _)
      refine (sigma_map_congr (pairing C ht e) (congrArg (fun s => s.2.1) (h i₀)) _ _ fun i =>
        (mk_sCast _ _ _).trans (h i)).trans ?_
      rw [pairing_precomp]
      exact mk_sCast _ _ _
    · refine ((pairing C ht e).sigma_bottomApp_one ha hb _ _ _).trans ?_
      exact ((BottomTransfer.precomp _).functor_sigma H a b hab v).trans
        ((BottomTransfer.precomp _).sigma_bottomApp_one ha hb _ _ _)

end Glue

section Points

variable {C : QCat.{u + 1}} {x t : kanComplexNerve.{u} _⦋0⦌} {L L' : SSet.{u + 1}}

/-- A family of maps to the fibre over `t` can take a common new bottom. -/
theorem isBottomedFamily_glue {ι : Type w} (i₀ : ι)
    (u : ι → (L ⟶ fiber (proj C) t)) :
    IsBottomedFamily (fun _ : ι => space C t) i₀
      (fun i => u i ≫ pullback.fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := fun d z =>
  ⟨fun i a b d' v _ hb => sigma_of_proj (proj_fst_app (u i) z) (fun h => by
    obtain rfl : b = ⟨Fin.last _⟩ := ULift.ext _ _ h
    rw [markLast_last] at hb
    exact one_ne_zero hb) v, fun i a b d' v ha _ => by
    have ha' : a.down = Fin.last _ := by
      by_contra h
      obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 h
      obtain rfl : a = ⟨c.castSucc⟩ := ULift.ext _ _ hc.symm
      rw [markLast_castSucc] at ha
      exact zero_ne_one ha
    rw [sigma_last _ ha', sigma_last _ ha']⟩

variable {S : Type u} (ht : IsTerminal (kanComplexNerveObj t))
  (e : kanComplexNerveObj x ≅ HigherCat.discrete.obj S) (i₀ : (kanComplexNerveObj x) _⦋0⦌)

/-- The simplices glued from families over `t` lie over `x`. -/
theorem δ_last_functor_pairing (u : (kanComplexNerveObj x) _⦋0⦌ → (L ⟶ fiber (proj C) t))
    (d : SimplexCategoryᵒᵖ) (z : L.obj d) :
    (SimplicialNerve (Spaces C)).δ (Fin.last _)
      (show (SimplicialNerve (Spaces C)) _⦋d.unop.len + 1⦌ from
        (pairing C ht e).functor (isBottomedFamily_glue i₀ u d z)) =
      (inclusion C).app d ((SSet.const x : L ⟶ _).app d z) := by
  refine ((pairing C ht e).functor_comap (isBottomedFamily_glue i₀ u d z)
    (SimplexCategory.δ (Fin.last (d.unop.len + 1))).toOrderHom.uliftMap
      ((isBottomedFamily_glue i₀ u d z).comap _)).symm.trans ?_
  refine (BottomTransfer.functor_of_zero _ _ fun a => ?_).trans ?_
  · exact congrArg (fun τ => τ a) (markLast_comp_δ (thr _ z))
  · rw [← inclusion_vertex]
    exact (NatTrans.naturality_apply (inclusion C) _ x).symm

/-- Maps to the fibres over a point, indexed by the vertices of a discrete Kan complex `x`, give a
map to the fibre over `x`. -/
noncomputable def glueFibre
    (u : (kanComplexNerveObj x) _⦋0⦌ → (L ⟶ fiber (proj C) t)) : L ⟶ fiber (proj C) x :=
  pullback.lift (transferMap (pairing C ht e) (isBottomedFamily_glue i₀ u) (SSet.const x)
    (δ_last_functor_pairing ht e i₀ u)) (stdSimplex.isTerminalObj₀.from _) (by
    rw [comp_const]
    rfl)

/-- Gluing is natural. -/
theorem comp_glueFibre
    (u : (kanComplexNerveObj x) _⦋0⦌ → (L ⟶ fiber (proj C) t)) (f : L' ⟶ L) :
    f ≫ glueFibre ht e i₀ u = glueFibre ht e i₀ fun i => f ≫ u i := by
  apply fiber_hom_ext
  rw [Category.assoc, glueFibre, glueFibre, pullback.lift_fst, pullback.lift_fst]
  rfl

/-- A map to the fibre over a discrete Kan complex is glued from its restrictions to the points. -/
theorem glueFibre_restrictFibre
    (u : L ⟶ fiber (proj C) x) :
    (glueFibre ht e i₀ fun i => u ≫ restrictFibre (SSet.const i)) = u := by
  apply fiber_hom_ext
  rw [glueFibre, pullback.lift_fst]
  ext d z
  have H := isBottomedFamily_fibre u (SSet.const (stdSimplex.obj₀Equiv.symm 0)) d z
  have hσ : (fun i : (kanComplexNerveObj x) _⦋0⦌ =>
      (((u ≫ restrictFibre (t := t) (SSet.const i)) ≫ pullback.fst _ _).app d z).cone) =
        fun i => (BottomTransfer.precomp (spaceMap (t := t) (SSet.const i) C)).functor H := by
    funext i
    rw [Category.assoc, restrictFibre, pullback.lift_fst]
    exact BottomTransfer.functor_congr (BottomTransfer.precomp (spaceMap (SSet.const i) C))
      (isBottomedFamily_fibre (fst _ _) (snd _ _) d (ι₀.app d (u.app d z))) H rfl rfl
  have H' := isBottomedFamily_glue i₀ (fun i => u ≫ restrictFibre (t := t) (SSet.const i)) d z
  rw [hσ] at H'
  exact Simplex.ext_cone
    ((BottomTransfer.functor_congr _ _ H' hσ rfl).trans (functor_pairing ht e H H'))

end Points

section TwoMorphisms

open Bicategory

variable {C : QCat.{u + 1}} {x t : kanComplexNerve.{u} _⦋0⦌} {S : Type u}

/-- Whiskering on the right with isomorphic morphisms identifies the same 2-morphisms. -/
theorem whiskerRight_eq_of_iso {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b} {α β : f ⟶ g}
    {r s : b ⟶ c} (φ : r ≅ s) (h : α ▷ s = β ▷ s) : α ▷ r = β ▷ r := by
  rw [← cancel_mono (g ◁ φ.hom), ← Bicategory.whisker_exchange, h, Bicategory.whisker_exchange]

/-- Simplices of maps out of the empty Kan complex are equal. -/
theorem sigma_eq_of_isEmpty (hx : IsEmpty ((kanComplexNerveObj x) _⦋0⦌)) {A A' B B' : Spaces C}
    (hA : A = space C x) (hA' : A' = space C x) (hB : B = B') {d : SimplexCategoryᵒᵖ}
    (s : (sHom A B).obj d) (s' : (sHom A' B').obj d) :
    (⟨A, B, s⟩ : Σ A B : Spaces C, (sHom A B).obj d) = ⟨A', B', s'⟩ := by
  subst hA hA' hB
  obtain rfl : s = s' := Functor.functorHom_ext fun n f => by
    ext ⟨k⟩
    exact hx.elim ((kanComplexNerveObj x).map (SimplexCategory.const ⦋0⦌ n.unop 0).op k)
  rfl

/-- There is at most one diagram of local systems on the empty space. -/
theorem eq_of_isEmpty (hx : IsEmpty ((kanComplexNerveObj x) _⦋0⦌)) {L : SSet.{u + 1}}
    (u u' : L ⟶ fiber (proj C) x) : u = u' := by
  apply fiber_hom_ext
  ext d z
  refine Simplex.ext_cone (enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_)
  by_cases hb : b.down = Fin.last _
  · by_cases ha : a.down = Fin.last _
    · exact (sigma_last _ ha v).trans (sigma_last _ ha v).symm
    · exact sigma_eq_of_isEmpty hx
        (congrArg Sigma.fst (sigma_of_proj (proj_fst_app u z) ha (Chains.id a (op ⦋0⦌))))
        (congrArg Sigma.fst (sigma_of_proj (proj_fst_app u' z) ha (Chains.id a (op ⦋0⦌))))
        (congrArg Sigma.fst ((sigma_last _ hb (Chains.id b (op ⦋0⦌))).trans
          (sigma_last _ hb (Chains.id b (op ⦋0⦌))).symm)) _ _
  · exact (sigma_of_proj (proj_fst_app u z) hb v).trans
      (sigma_of_proj (proj_fst_app u' z) hb v).symm

variable [InnerFibration (proj C)] {T : QCat.{u + 1}}

/-- **There is at most one 2-morphism between two families of local systems on the empty space.** -/
theorem subsingleton_hom_of_isEmpty (hx : IsEmpty ((kanComplexNerveObj x) _⦋0⦌))
    (c d : T ⟶ fiberQCat (proj C) x) : Subsingleton (c ⟶ d) := ⟨fun α β => by
  obtain ⟨w, hw⟩ := exists_isHomotopyClass_of_hom α
  obtain ⟨w', hw'⟩ := exists_isHomotopyClass_of_hom β
  obtain rfl := eq_of_isEmpty hx w w'
  obtain ⟨_, _, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  obtain ⟨_, _, rfl⟩ := (isHomotopyClass_iff _ _).1 hw'
  rfl⟩

/-- **2-morphisms between families of local systems on a discrete space are determined by their
pullbacks to its points.** -/
theorem eq_of_whiskerRight_points (ht : IsTerminal (kanComplexNerveObj t))
    (e : kanComplexNerveObj x ≅ HigherCat.discrete.obj S)
    (F : ∀ i : SSet.Edge t x, FiberAdjunction (proj C) i) {c d : T ⟶ fiberQCat (proj C) x}
    {α β : c ⟶ d} (h : ∀ i, α ▷ (F i).pull = β ▷ (F i).pull) : α = β := by
  rcases isEmpty_or_nonempty ((kanComplexNerveObj x) _⦋0⦌) with hx | ⟨⟨i₀⟩⟩
  · exact (subsingleton_hom_of_isEmpty hx c d).elim _ _
  obtain ⟨w, hw⟩ := exists_isHomotopyClass_of_hom α
  obtain ⟨w', hw'⟩ := exists_isHomotopyClass_of_hom β
  have key : ∀ i : (kanComplexNerveObj x) _⦋0⦌, ∃ σ : T.obj ⊗ Δ[2] ⟶ fiber (proj C) t,
      T.obj ◁ stdSimplex.δ 2 ≫ σ = (fst _ _ ≫ c.hom) ≫ restrictFibre (SSet.const i) ∧
        T.obj ◁ stdSimplex.δ 0 ≫ σ = w ≫ restrictFibre (SSet.const i) ∧
          T.obj ◁ stdSimplex.δ 1 ≫ σ = w' ≫ restrictFibre (SSet.const i) := by
    intro i
    obtain ⟨φ⟩ := (isCartesianPull_restrictHomotopy (C := C) (t := t) (SSet.const i)).nonempty_iso
      (isCartesianPull_pullHomotopy (F _))
    exact (isCompositeOver_fiber_iff _ _ _).1 ((comp_eq_iff_isCompositeOver
      (isHomotopyClass_id (c ≫ ObjectProperty.homMk (restrictFibre (SSet.const i))))
      (isHomotopyClass_whiskerRight hw _) (isHomotopyClass_whiskerRight hw' _)).1
        ((Category.id_comp _).trans (whiskerRight_eq_of_iso φ (h _))))
  choose σ h₂ h₀ h₁ using key
  rw [← Category.id_comp α]
  refine (comp_eq_iff_isCompositeOver (isHomotopyClass_id c) hw hw').2
    ((isCompositeOver_fiber_iff _ _ _).2 ⟨glueFibre ht e i₀ σ, ?_, ?_, ?_⟩)
  · rw [comp_glueFibre, funext h₂, glueFibre_restrictFibre]
  · rw [comp_glueFibre, funext h₀, glueFibre_restrictFibre]
  · rw [comp_glueFibre, funext h₁, glueFibre_restrictFibre]

end TwoMorphisms

end ComplementaryLemmas.LocalSystemFibre
