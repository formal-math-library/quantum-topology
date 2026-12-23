/-
Extension of families of cocones from the boundary of a simplex.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Family
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Simplices

/-!
# Extension of families of cocones

A family of cocones indexed by the boundary of `Δ[n + 1]` whose cocone at the vertex `0` is
universal extends to a family indexed by `Δ[n + 1]`:
`FactorizationHomology.Bridge.CoconeFamily.exists_extension`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K W : SSet.{w + 2}} {P : CellMap k K}

theorem comp_eq_self_of_eq_id {X Z : PrOp.Fam.{w} k} {L : X ⟶ Z} {u : Z ⟶ Z} (hu : u = 𝟙 Z) :
    L ≫ u = L :=
  hu ▸ Category.comp_id L

theorem twoMap_self (X : Fin 2 → PrOp.Fam.{w} k) (f : X 0 ⟶ X 1) {i : Fin 2} (h : i ≤ i) :
    OrderData.twoMap X f h = 𝟙 (X i) :=
  (OrderData.two X f).map_refl i

theorem eqToHom_heq_eqToHom {X Y : PrOp.Fam.{w} k} {f f' g g' : X ⟶ Y} (h : f = g)
    (h' : f' = g') (hf : f = f') : eqToHom h ≍ eqToHom h' := by
  subst hf h h'
  rfl

/-- A morphism equal to the identity leaves the isomorphism of a degenerate edge trivial. -/
theorem nu_id_aux {X Z : PrOp.Fam.{w} k} {L : X ⟶ Z} {u : Z ⟶ Z} (hu : u = 𝟙 Z)
    {vc : u ⟶ u ≫ u} (hv : ∃ h, vc = eqToHom h) (n : L ≫ u ⟶ L)
    (h : PrOp.Fam.whiskerLeft L vc ≫ PrOp.Fam.whiskerRight n u ≫ n = n) (e : L ≫ u = L) :
    n = eqToHom e := by
  subst hu
  obtain ⟨e', rfl⟩ := hv
  refine cell_ext fun x => ?_
  have key : ∀ {C : Type (w + 1)} [Category.{w} C] {A : C} (p : A ⟶ A), IsIso p →
      p ≫ p = p → p = 𝟙 A := fun {C} _ {A} p hp hpp =>
    (cancel_epi p).1 (hpp.trans (Category.comp_id _).symm)
  refine key (A := (Hom.functor L).obj x) (cellApp n x) (Iso.isIso_hom (n.1.app x)) ?_
  have h' := congrArg (fun θ => cellApp θ x) h
  rw [whiskerLeft_eqToHom] at h'
  exact (congrArg (· ≫ cellApp n x) ((cellApp_whiskerRight n (𝟙 Z) x))).symm.trans
    ((Category.id_comp _).symm.trans h')

theorem cellApp_whiskerRight_comp {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (a : f ⟶ f') (b : f' ≫ g ⟶ h) (x : X.total) :
    cellApp (PrOp.Fam.whiskerRight a g ≫ b) x = (Hom.functor g).map (cellApp a x) ≫ cellApp b x :=
  congrArg (· ≫ cellApp b x) (cellApp_whiskerRight a g x)

/-- The components of the equation of a triangle. -/
theorem triangle_app {X Z₀ Z₁ Z₂ : PrOp.Fam.{w} k} {L₀ : X ⟶ Z₀} {L₁ : X ⟶ Z₁} {L₂ : X ⟶ Z₂}
    {M₀₁ : Z₀ ⟶ Z₁} {M₁₂ : Z₁ ⟶ Z₂} {M₀₂ : Z₀ ⟶ Z₂} {C : M₀₂ ⟶ M₀₁ ≫ M₁₂}
    {n₀₁ : L₀ ≫ M₀₁ ⟶ L₁} {n₁₂ : L₁ ≫ M₁₂ ⟶ L₂} {n₀₂ : L₀ ≫ M₀₂ ⟶ L₂}
    (h : PrOp.Fam.whiskerLeft L₀ C ≫ PrOp.Fam.whiskerRight n₀₁ M₁₂ ≫ n₁₂ = n₀₂) (x : X.total) :
    cellApp C ((Hom.functor L₀).obj x) ≫ (Hom.functor M₁₂).map (cellApp n₀₁ x) ≫ cellApp n₁₂ x =
      cellApp n₀₂ x :=
  (congrArg₂ (· ≫ ·) (cellApp_whiskerLeft L₀ C x).symm
    (cellApp_whiskerRight_comp n₀₁ n₁₂ x).symm).trans (congrArg (fun θ => cellApp θ x) h)

/-- The components of two isomorphisms of cocones one after the other. -/
theorem square₂_aux {X Y Z₀ Z₁ Z₂ : PrOp.Fam.{w} k} {p : X ⟶ Y} {L₀ : X ⟶ Z₀} {L₀' : Y ⟶ Z₀}
    {L₁ : X ⟶ Z₁} {L₁' : Y ⟶ Z₁} {L₂ : X ⟶ Z₂} {L₂' : Y ⟶ Z₂} {f : Z₀ ⟶ Z₁} {g : Z₁ ⟶ Z₂}
    {c₀ : L₀ ⟶ p ≫ L₀'} {c₁ : L₁ ⟶ p ≫ L₁'} {c₂ : L₂ ⟶ p ≫ L₂'} {a : L₀ ≫ f ⟶ L₁}
    {a' : L₀' ≫ f ⟶ L₁'} {b : L₁ ≫ g ⟶ L₂} {b' : L₁' ≫ g ⟶ L₂'} (x : X.total)
    (h : cellApp a x ≫ cellApp c₁ x =
      (Hom.functor f).map (cellApp c₀ x) ≫ cellApp a' ((Hom.functor p).obj x))
    (h' : cellApp b x ≫ cellApp c₂ x =
      (Hom.functor g).map (cellApp c₁ x) ≫ cellApp b' ((Hom.functor p).obj x)) :
    cellApp (PrOp.Fam.whiskerRight a g ≫ b) x ≫ cellApp c₂ x =
      cellApp (PrOp.Fam.whiskerRight c₀ (f ≫ g)) x ≫
        cellApp (PrOp.Fam.whiskerRight a' g ≫ b') ((Hom.functor p).obj x) := by
  rw [cellApp_whiskerRight_comp, cellApp_whiskerRight_comp, cellApp_whiskerRight]
  exact comp_square (((Hom.functor g).map_comp _ _).symm.trans
    ((congrArg (Hom.functor g).map h).trans ((Hom.functor g).map_comp _ _))) h'

/-- The equation of four elements from the equations of their triangles at a fifth. -/
theorem cocycle_of_comp_nu {A B C : Type*} [Category A] [Category B] [Category C] {F₁₂ : A ⥤ B}
    {F₁₃ : A ⥤ C} {G : B ⥤ C} (t : F₁₃ ⟶ F₁₂ ⋙ G) {z z' : A} (u : z ⟶ z') [IsIso u] {P s : C}
    {q r : B} (a : P ⟶ G.obj q) (b : q ⟶ F₁₂.obj z) (d : P ⟶ F₁₃.obj z) (νjl : F₁₂.obj z' ⟶ r)
    [IsIso νjl] (νls : G.obj r ⟶ s) [IsIso νls] {νil : q ⟶ r} {νjs : F₁₃.obj z' ⟶ s}
    {νis : P ⟶ s} (h₁ : b ≫ F₁₂.map u ≫ νjl = νil) (h₂ : a ≫ G.map νil ≫ νls = νis)
    (h₃ : t.app z' ≫ G.map νjl ≫ νls = νjs) (h₄ : d ≫ F₁₃.map u ≫ νjs = νis) :
    a ≫ G.map b = d ≫ t.app z := by
  rw [← h₁, ← h₄, ← h₃, t.naturality_assoc, Functor.comp_map] at h₂
  simp only [Functor.map_comp, Category.assoc] at h₂
  rw [← Category.assoc a, ← Category.assoc d] at h₂
  exact (cancel_mono (G.map (F₁₂.map u) ≫ G.map νjl ≫ νls)).1 h₂

namespace CoconeFamily

theorem heq_of_nu {V V' : CellMap k W} (h : V = V') {D : CoconeFamily P V}
    {D' : CoconeFamily P V'} (hc : ∀ v, D.cone v ≍ D'.cone v)
    (hn : ∀ {v v' : W _⦋0⦌} (f : SSet.Edge v v') (a : K _⦋0⦌), D.nu f a ≍ D'.nu f a) :
    D ≍ D' := by
  subst h
  obtain ⟨cone, nu, _, _⟩ := D
  obtain ⟨cone', nu', _, _⟩ := D'
  obtain rfl : cone = cone' := funext fun v => eq_of_heq (hc v)
  obtain rfl : @nu = @nu' := by
    funext v v' f a
    exact eq_of_heq (hn f a)
  rfl

variable {V : CellMap k W} (D : CoconeFamily P V)

theorem nu_heq {v v' u u' : W _⦋0⦌} {f : SSet.Edge v v'} {g : SSet.Edge u u'} (hv : v = u)
    (hv' : v' = u') (he : f.edge = g.edge) (a : K _⦋0⦌) : D.nu f a ≍ D.nu g a := by
  subst hv hv'
  obtain rfl : f = g := SSet.Edge.ext he
  rfl

theorem nu_id (v : W _⦋0⦌) (a : K _⦋0⦌) :
    D.nu (SSet.Edge.id v) a = eqToHom (by rw [V.map_id, Category.comp_id]) :=
  nu_id_aux (V.map_id v) ⟨_, V.cell_idComp _⟩ _ (D.comp_nu _ a) _

/-- The isomorphism of an edge as an isomorphism of cocones. -/
def nuHom (hV : V.IsUnary) {v v' : W _⦋0⦌} (f : SSet.Edge v v') :
    (D.cone v).postcomp (V.map f) (hV.index_map f) ⟶ D.cone v' where
  app := D.nu f
  comm e x := (D.comm f e x).trans
    (congrArg (· ≫ _) (cellApp_whiskerRight ((D.cone v).cell e) (V.map f) x).symm)

/-- The isomorphism of two edges as an isomorphism of cocones. -/
def nuHom₂ (hV : V.IsUnary) {v₀ v₁ v₂ : W _⦋0⦌} (f : SSet.Edge v₀ v₁) (g : SSet.Edge v₁ v₂) :
    (D.cone v₀).postcomp (V.map f ≫ V.map g) (IsUnaryHom.comp (hV.index_map f) (hV.index_map g)) ⟶
      D.cone v₂ where
  app a := PrOp.Fam.whiskerRight (D.nu f a) (V.map g) ≫ D.nu g a
  comm e x := square₂_aux x (D.comm f e x) (D.comm g e x)

/-- A triangle at a vertex with universal cocone has exactly one isomorphism with the equation of
the family. -/
theorem exists_cell_nu (hV : V.IsUnary) {v₀ v₁ v₂ : W _⦋0⦌} (hU : (D.cone v₀).IsUniversal)
    (f₀₁ : SSet.Edge v₀ v₁) (f₁₂ : SSet.Edge v₁ v₂) (f₀₂ : SSet.Edge v₀ v₂) :
    ∃ γ : V.map f₀₂ ⟶ V.map f₀₁ ≫ V.map f₁₂, ∀ a,
      PrOp.Fam.whiskerLeft ((D.cone v₀).leg a) γ ≫
        PrOp.Fam.whiskerRight (D.nu f₀₁ a) (V.map f₁₂) ≫ D.nu f₁₂ a = D.nu f₀₂ a := by
  obtain ⟨γ, hγ⟩ := hU.exists_cell (hV.card_obj v₂)
    (D.nuHom hV f₀₂ ≫ Groupoid.inv (D.nuHom₂ hV f₀₁ f₁₂))
  refine ⟨γ, fun a => ?_⟩
  have h : PrOp.Fam.whiskerLeft ((D.cone v₀).leg a) γ = D.nu f₀₂ a ≫
      Groupoid.inv (PrOp.Fam.whiskerRight (D.nu f₀₁ a) (V.map f₁₂) ≫ D.nu f₁₂ a) :=
    cell_ext fun x => (cellApp_whiskerLeft _ _ _).trans (hγ a x)
  rw [h]
  exact ((Category.assoc _ _ _).trans (congrArg (D.nu f₀₂ a ≫ ·) (Groupoid.inv_comp _))).trans
    (Category.comp_id _)

end CoconeFamily

/-! ### The boundary of a simplex -/

open CellMap

variable {n : ℕ}

theorem eq_zero_of_not_mem {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (ht : (simplexTri.{w} h h').simplex ∉ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌)) : i = 0 := by
  by_contra hi
  refine ht fun hsurj => ?_
  obtain ⟨q, hq⟩ := hsurj 0
  fin_cases q
  · exact hi hq
  · exact hi (le_antisymm (le_of_le_of_eq h hq) (Fin.zero_le _))
  · exact hi (le_antisymm (le_of_le_of_eq (h.trans h') hq) (Fin.zero_le _))

theorem eq_zero_of_not_mem_tet {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (ht : simplexTet.{w} h₁ h₂ h₃ ∉ (SSet.boundary.{w + 2} n).obj (op ⦋3⦌)) : i = 0 := by
  by_contra hi
  refine ht fun hsurj => ?_
  obtain ⟨q, hq⟩ := hsurj 0
  fin_cases q
  · exact hi hq
  · exact hi (le_antisymm (le_of_le_of_eq h₁ hq) (Fin.zero_le _))
  · exact hi (le_antisymm (le_of_le_of_eq (h₁.trans h₂) hq) (Fin.zero_le _))
  · exact hi (le_antisymm (le_of_le_of_eq ((h₁.trans h₂).trans h₃) hq) (Fin.zero_le _))

namespace CoconeFamily

section Fill

variable {V : CellMap k (∂Δ[n] : SSet.{w + 2})} (D : CoconeFamily P V) (hn : 2 ≤ n)
  (hV : V.IsUnary) (hU : (D.cone (boundaryPt (le_trans one_le_two hn) 0)).IsUniversal)

theorem exists_fillCell {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (ht : (simplexTri.{w} h h').simplex ∉ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌))
    (hV : V.IsUnary) (hU : (D.cone (boundaryPt (le_trans one_le_two hn) 0)).IsUniversal) :
    ∃ γ : V.map (boundaryEdge hn (h.trans h')) ⟶
        V.map (boundaryEdge hn h) ≫ V.map (boundaryEdge hn h'), ∀ a,
      PrOp.Fam.whiskerLeft ((D.cone _).leg a) γ ≫
        PrOp.Fam.whiskerRight (D.nu (boundaryEdge hn h) a) (V.map (boundaryEdge hn h')) ≫
          D.nu (boundaryEdge hn h') a = D.nu (boundaryEdge hn (h.trans h')) a := by
  obtain rfl := eq_zero_of_not_mem h h' ht
  exact D.exists_cell_nu hV hU _ _ _

open Classical in
/-- The isomorphism of three vertices of a simplex. -/
def fillCell {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    V.map (boundaryEdge hn (h.trans h')) ⟶
      V.map (boundaryEdge hn h) ≫ V.map (boundaryEdge hn h') :=
  if ht : (simplexTri.{w} h h').simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) then
    V.cell (boundaryTri hn h h' ht)
  else (D.exists_fillCell hn h h' ht hV hU).choose

theorem fillCell_spec {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (a : K _⦋0⦌) :
    PrOp.Fam.whiskerLeft ((D.cone _).leg a) (D.fillCell hn hV hU h h') ≫
        PrOp.Fam.whiskerRight (D.nu (boundaryEdge hn h) a) (V.map (boundaryEdge hn h')) ≫
          D.nu (boundaryEdge hn h') a = D.nu (boundaryEdge hn (h.trans h')) a := by
  unfold fillCell
  split
  · exact D.comp_nu _ a
  · exact (D.exists_fillCell hn h h' ‹_› hV hU).choose_spec a

theorem fillCell_of_mem {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (ht) :
    D.fillCell hn hV hU h h' = V.cell (boundaryTri hn h h' ht) :=
  dif_pos ht

theorem cellApp_fillCell_spec {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (a : K _⦋0⦌)
    (x : (P.obj a).total) :
    cellApp (D.fillCell hn hV hU h h') ((Hom.functor ((D.cone _).leg a)).obj x) ≫
        (Hom.functor (V.map (boundaryEdge hn h'))).map
          (cellApp (D.nu (boundaryEdge hn h) a) x) ≫
        cellApp (D.nu (boundaryEdge hn h') a) x =
      cellApp (D.nu (boundaryEdge hn (h.trans h')) a) x :=
  triangle_app (D.fillCell_spec hn hV hU h h' a) x

theorem fillCell_cocycle {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (_ : i < j) (_ : j < l) (_ : l < m)
    (x : (V.obj (boundaryPt (le_trans one_le_two hn) i)).total) :
    cellApp (D.fillCell hn hV hU (h₁.trans h₂) h₃) x ≫
        (Hom.functor (V.map (boundaryEdge hn h₃))).map
          (cellApp (D.fillCell hn hV hU h₁ h₂) x) =
      cellApp (D.fillCell hn hV hU h₁ (h₂.trans h₃)) x ≫
        cellApp (D.fillCell hn hV hU h₂ h₃)
          ((Hom.functor (V.map (boundaryEdge hn h₁))).obj x) := by
  by_cases hτ : simplexTet.{w} h₁ h₂ h₃ ∈ (SSet.boundary.{w + 2} n).obj (op ⦋3⦌)
  · have face : ∀ {a b c : Fin (n + 1)} (p : a ≤ b) (p' : b ≤ c) (q : Fin 4),
        (Δ[n] : SSet.{w + 2}).δ q (simplexTet h₁ h₂ h₃) = (simplexTri p p').simplex →
        (simplexTri.{w} p p').simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) :=
      fun p p' q hq => hq ▸ (SSet.boundary.{w + 2} n).map (SimplexCategory.δ q).op hτ
    have s₀ : (Δ[n] : SSet.{w + 2}).δ 0 (simplexTet h₁ h₂ h₃) = (simplexTri h₂ h₃).simplex :=
      SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
    have s₁ : (Δ[n] : SSet.{w + 2}).δ 1 (simplexTet h₁ h₂ h₃) =
        (simplexTri (h₁.trans h₂) h₃).simplex :=
      SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
    have s₂ : (Δ[n] : SSet.{w + 2}).δ 2 (simplexTet h₁ h₂ h₃) =
        (simplexTri h₁ (h₂.trans h₃)).simplex :=
      SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
    have s₃ : (Δ[n] : SSet.{w + 2}).δ 3 (simplexTet h₁ h₂ h₃) = (simplexTri h₁ h₂).simplex :=
      SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
    rw [D.fillCell_of_mem hn hV hU _ _ (face _ _ 1 s₁), D.fillCell_of_mem hn hV hU _ _
      (face _ _ 3 s₃), D.fillCell_of_mem hn hV hU _ _ (face _ _ 2 s₂),
      D.fillCell_of_mem hn hV hU _ _ (face _ _ 0 s₀)]
    refine V.cocycle _ _ _ _ (⟨simplexTet h₁ h₂ h₃, hτ⟩ : (∂Δ[n] : SSet.{w + 2}) _⦋3⦌)
      ?_ ?_ ?_ ?_ x
    · exact Subtype.ext s₀
    · exact Subtype.ext s₁
    · exact Subtype.ext s₂
    · exact Subtype.ext s₃
  · obtain rfl := eq_zero_of_not_mem_tet h₁ h₂ h₃ hτ
    let γ : V.map (boundaryEdge hn ((h₁.trans h₂).trans h₃)) ⟶
        (V.map (boundaryEdge hn h₁) ≫ V.map (boundaryEdge hn h₂)) ≫
          V.map (boundaryEdge hn h₃) :=
      D.fillCell hn hV hU (h₁.trans h₂) h₃ ≫
        PrOp.Fam.whiskerRight (D.fillCell hn hV hU h₁ h₂) _
    let γ' : V.map (boundaryEdge hn ((h₁.trans h₂).trans h₃)) ⟶
        (V.map (boundaryEdge hn h₁) ≫ V.map (boundaryEdge hn h₂)) ≫
          V.map (boundaryEdge hn h₃) :=
      D.fillCell hn hV hU h₁ (h₂.trans h₃) ≫
        PrOp.Fam.whiskerLeft _ (D.fillCell hn hV hU h₂ h₃)
    have hγ : ∀ y, cellApp γ y = cellApp (D.fillCell hn hV hU (h₁.trans h₂) h₃) y ≫
        (Hom.functor (V.map (boundaryEdge hn h₃))).map
          (cellApp (D.fillCell hn hV hU h₁ h₂) y) :=
      fun y => congrArg (_ ≫ ·) (cellApp_whiskerRight _ _ y)
    have hγ' : ∀ y, cellApp γ' y = cellApp (D.fillCell hn hV hU h₁ (h₂.trans h₃)) y ≫
        cellApp (D.fillCell hn hV hU h₂ h₃)
          ((Hom.functor (V.map (boundaryEdge hn h₁))).obj y) :=
      fun y => congrArg (_ ≫ ·) (cellApp_whiskerLeft _ _ y)
    have e : γ = γ' := hU.cell_ext (hV.card_obj _)
      (IsUnaryHom.comp (IsUnaryHom.comp (hV.index_map _) (hV.index_map _)) (hV.index_map _))
      γ γ' fun a z => by
        rw [hγ, hγ']
        have i₁ := Iso.isIso_hom ((D.nu (boundaryEdge hn h₁) a).1.app z)
        have i₂ := Iso.isIso_hom ((D.nu (boundaryEdge hn h₂) a).1.app z)
        have i₃ := Iso.isIso_hom ((D.nu (boundaryEdge hn h₃) a).1.app z)
        exact @cocycle_of_comp_nu _ _ _ _ _ _ _ _ _ (D.fillCell hn hV hU h₂ h₃).1.hom _ _
          (cellApp (D.nu (boundaryEdge hn h₁) a) z) i₁ _ _ _ _ _ _ _
          (cellApp (D.nu (boundaryEdge hn h₂) a) z) i₂
          (cellApp (D.nu (boundaryEdge hn h₃) a) z) i₃ _ _ _
          (D.cellApp_fillCell_spec hn hV hU h₁ h₂ a z)
          (D.cellApp_fillCell_spec hn hV hU (h₁.trans h₂) h₃ a z)
          (D.cellApp_fillCell_spec hn hV hU h₂ h₃ a z)
          (D.cellApp_fillCell_spec hn hV hU h₁ (h₂.trans h₃) a z)
    exact (hγ x).symm.trans ((congrArg (fun θ => cellApp θ x) e).trans (hγ' x))

theorem boundaryEdge_eq {v v' : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌} (e : SSet.Edge v v')
    (h : boundaryPos v ≤ boundaryPos v') : (boundaryEdge hn h).edge = e.edge :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun q => by
    fin_cases q
    · exact (congrArg boundaryPos e.src_eq).symm
    · exact (congrArg boundaryPos e.tgt_eq).symm)

include D hn hV hU in
/-- Extension over a simplex of dimension at least two. -/
theorem exists_extension_two : ∃ V' : CellMap k (Δ[n] : SSet.{w + 2}), V'.IsUnary ∧
    V'.comap (∂Δ[n]).ι = V ∧ ∃ D' : CoconeFamily P V', D'.comap (∂Δ[n]).ι ≍ D := by
  let O := fillData hn V (D.fillCell hn hV hU) (D.fillCell_of_mem hn hV hU)
    (D.fillCell_cocycle hn hV hU)
  let D' : CoconeFamily P (ofOrder O) :=
    { cone := fun v => D.cone (boundaryPt (le_trans one_le_two hn) (simplexPos v))
      nu := fun f a => D.nu (boundaryEdge hn (simplexPos_le f)) a
      comm := fun f _ _ e x => D.comm (boundaryEdge hn (simplexPos_le f)) e x
      comp_nu := fun {_ _ _ f₀₁ f₁₂ _} _ a =>
        D.fillCell_spec hn hV hU (simplexPos_le f₀₁) (simplexPos_le f₁₂) a }
  refine ⟨ofOrder O, ⟨fun _ => hV.card_obj _, fun _ i => hV.index_map _ i⟩,
    comap_fill hn V _ _ _, D', heq_of_nu (comap_fill hn V _ _ _) (fun v => ?_) fun f a => ?_⟩
  · exact congr_arg_heq D.cone (boundaryPt_simplexPos _ v)
  · exact D.nu_heq (boundaryPt_simplexPos _ _) (boundaryPt_simplexPos _ _)
      (boundaryEdge_eq hn f _) a

end Fill

section One

variable {V : CellMap k (∂Δ[1] : SSet.{w + 2})} (D : CoconeFamily P V)

/-- The morphisms from a cocone to a cocone over one morphism. -/
def nuTwo {f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)} {hf : IsUnaryHom f}
    (θ : (D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶ D.cone (boundaryPt le_rfl 1))
    {i j : Fin 2} (h : i ≤ j) (a : K _⦋0⦌) :
    (D.cone (boundaryPt le_rfl i)).leg a ≫
        OrderData.twoMap (fun i => V.obj (boundaryPt le_rfl i)) f h ⟶
      (D.cone (boundaryPt le_rfl j)).leg a :=
  match i, j, h with
  | 0, 0, _ =>
    eqToHom (comp_eq_self_of_eq_id (twoMap_self (fun i => V.obj (boundaryPt le_rfl i)) f le_rfl))
  | 0, 1, _ => θ.app a
  | 1, 1, _ =>
    eqToHom (comp_eq_self_of_eq_id (twoMap_self (fun i => V.obj (boundaryPt le_rfl i)) f le_rfl))
  | 1, 0, h => absurd h (by decide)

theorem nuTwo_self {f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)}
    {hf : IsUnaryHom f}
    (θ : (D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶ D.cone (boundaryPt le_rfl 1))
    {i : Fin 2} (h : i ≤ i) (a : K _⦋0⦌) : ∃ e, D.nuTwo θ h a = eqToHom e := by
  rcases fin_two_cases i with rfl | rfl <;>
    exact ⟨comp_eq_self_of_eq_id (twoMap_self (fun i => V.obj (boundaryPt le_rfl i)) f h), rfl⟩

theorem comm_self_aux {X Y Z : PrOp.Fam.{w} k} {u : Z ⟶ Z} (hu : u = 𝟙 Z) {f : X ⟶ Y}
    {La : X ⟶ Z} {Lb : Y ⟶ Z} (ea : La ≫ u = La) (eb : Lb ≫ u = Lb) (c : La ⟶ f ≫ Lb)
    (x : X.total) :
    cellApp (eqToHom ea) x ≫ cellApp c x =
      (Hom.functor u).map (cellApp c x) ≫ cellApp (eqToHom eb) ((Hom.functor f).obj x) := by
  subst hu
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem comp_self_left {X Z E : PrOp.Fam.{w} k} {u : Z ⟶ Z} (hu : u = 𝟙 Z) {L : X ⟶ Z}
    {M : Z ⟶ E} {L' : X ⟶ E} {C : M ⟶ u ≫ M} (hC : ∃ e, C = eqToHom e) {θ : L ≫ u ⟶ L}
    (hθ : ∃ e, θ = eqToHom e) (ν : L ≫ M ⟶ L') :
    PrOp.Fam.whiskerLeft L C ≫ PrOp.Fam.whiskerRight θ M ≫ ν = ν := by
  subst hu
  obtain ⟨e, rfl⟩ := hC
  obtain ⟨e', rfl⟩ := hθ
  rw [whiskerLeft_eqToHom, whiskerRight_eqToHom]
  exact (congrArg (fun s => s ≫ _) rfl).trans ((Category.id_comp _).trans (Category.id_comp _))

theorem comp_self_right {X Z E : PrOp.Fam.{w} k} {u : E ⟶ E} (hu : u = 𝟙 E) {L : X ⟶ Z}
    {M : Z ⟶ E} {L' : X ⟶ E} {C : M ⟶ M ≫ u} (hC : ∃ e, C = eqToHom e) {θ : L' ≫ u ⟶ L'}
    (hθ : ∃ e, θ = eqToHom e) (ν : L ≫ M ⟶ L') :
    PrOp.Fam.whiskerLeft L C ≫ PrOp.Fam.whiskerRight ν u ≫ θ = ν := by
  subst hu
  obtain ⟨e, rfl⟩ := hC
  obtain ⟨e', rfl⟩ := hθ
  refine cell_ext fun x => ?_
  rw [whiskerLeft_eqToHom]
  change 𝟙 _ ≫ cellApp (PrOp.Fam.whiskerRight ν (𝟙 E)) x ≫ 𝟙 _ = cellApp ν x
  rw [cellApp_whiskerRight]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem nuTwo_comm {f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)}
    {hf : IsUnaryHom f}
    (θ : (D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶ D.cone (boundaryPt le_rfl 1))
    {i j : Fin 2} (h : i ≤ j) {a b : K _⦋0⦌} (e : SSet.Edge a b) (x : (P.obj a).total) :
    cellApp (D.nuTwo θ h a) x ≫ cellApp ((D.cone (boundaryPt le_rfl j)).cell e) x =
      (Hom.functor (OrderData.twoMap (fun i => V.obj (boundaryPt le_rfl i)) f h)).map
          (cellApp ((D.cone (boundaryPt le_rfl i)).cell e) x) ≫
        cellApp (D.nuTwo θ h b) ((Hom.functor (P.map e)).obj x) := by
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact comm_self_aux rfl (comp_eq_self_of_eq_id rfl) (comp_eq_self_of_eq_id rfl) _ x
  · exact (θ.comm e x).trans (congrArg (· ≫ _) (cellApp_whiskerRight _ f x))
  · exact absurd h (by decide)
  · exact comm_self_aux rfl (comp_eq_self_of_eq_id rfl) (comp_eq_self_of_eq_id rfl) _ x

theorem nuTwo_comp {f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)}
    {hf : IsUnaryHom f}
    (θ : (D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶ D.cone (boundaryPt le_rfl 1))
    {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (a : K _⦋0⦌) :
    PrOp.Fam.whiskerLeft ((D.cone (boundaryPt le_rfl i)).leg a)
        ((OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).cell h h') ≫
      PrOp.Fam.whiskerRight (D.nuTwo θ h a)
        (OrderData.twoMap (fun i => V.obj (boundaryPt le_rfl i)) f h') ≫ D.nuTwo θ h' a =
      D.nuTwo θ (h.trans h') a := by
  rcases OrderData.fin_two_eq_or h h' with rfl | rfl
  · exact comp_self_left
      (C := (OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).cell h h')
      ((OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).map_refl i)
      ⟨OrderData.twoMap_trans (fun i => V.obj (boundaryPt le_rfl i)) f h h', rfl⟩
      (D.nuTwo_self θ h a) _
  · exact comp_self_right
      (C := (OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).cell h h')
      ((OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).map_refl j)
      ⟨OrderData.twoMap_trans (fun i => V.obj (boundaryPt le_rfl i)) f h h', rfl⟩
      (D.nuTwo_self θ h' a) _

theorem nuTwo_heq_nu {f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)}
    {hf : IsUnaryHom f}
    (θ : (D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶ D.cone (boundaryPt le_rfl 1))
    {i j : Fin 2} (h : i ≤ j) (hij : i = j) (a : K _⦋0⦌) :
    D.nuTwo θ h a ≍ D.nu (SSet.Edge.id (boundaryPt le_rfl i)) a := by
  subst hij
  obtain ⟨e, he⟩ := D.nuTwo_self θ h a
  rw [he, D.nu_id]
  exact eqToHom_heq_eqToHom _ _ (congrArg ((D.cone (boundaryPt le_rfl i)).leg a ≫ ·)
    (((OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f).map_refl i).trans (V.map_id _).symm))

include D in
/-- Extension over a simplex of dimension one. -/
theorem exists_extension_one (hV : V.IsUnary)
    (hU : (D.cone (boundaryPt le_rfl 0)).IsUniversal) :
    ∃ V' : CellMap k (Δ[1] : SSet.{w + 2}), V'.IsUnary ∧
      V'.comap (∂Δ[1]).ι = V ∧ ∃ D' : CoconeFamily P V', D'.comap (∂Δ[1]).ι ≍ D := by
  obtain ⟨f, hf, ⟨θ⟩⟩ := hU.exists_fac (hV.card_obj _) (D.cone (boundaryPt le_rfl 1))
  let O := OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f
  have hO : ∀ {i j : Fin 2} (h : i ≤ j),
      IsUnaryHom (OrderData.twoMap (fun i => V.obj (boundaryPt le_rfl i)) f h) := by
    intro i j h
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact isUnaryHom_id _
    · exact hf
    · exact absurd h (by decide)
    · exact isUnaryHom_id _
  let D' : CoconeFamily P (ofOrder O) :=
    { cone := fun v => D.cone (boundaryPt le_rfl (simplexPos v))
      nu := fun e a => D.nuTwo θ (simplexPos_le e) a
      comm := fun e _ _ e' x => D.nuTwo_comm θ (simplexPos_le e) e' x
      comp_nu := fun {_ _ _ e₀₁ e₁₂ _} _ a =>
        D.nuTwo_comp θ (simplexPos_le e₀₁) (simplexPos_le e₁₂) a }
  refine ⟨ofOrder O, ⟨fun _ => hV.card_obj _, fun _ i => hO _ i⟩, comap_two V f, D',
    heq_of_nu (comap_two V f) (fun v => congr_arg_heq D.cone (boundaryPt_simplexPos _ v))
      fun {v v'} e a => ?_⟩
  have hp : boundaryPos v = boundaryPos v' := by
    by_contra hne
    refine e.edge.2 fun q => ?_
    have h₀ : e.edge.1 0 = boundaryPos v := congrArg boundaryPos e.src_eq
    have h₁ : e.edge.1 1 = boundaryPos v' := congrArg boundaryPos e.tgt_eq
    rcases (show q = boundaryPos v ∨ q = boundaryPos v' by omega) with rfl | rfl
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
  refine (D.nuTwo_heq_nu θ (simplexPos_le (e.map (∂Δ[1]).ι)) hp a).trans
    (D.nu_heq (boundaryPt_simplexPos _ v) ((congrArg _ hp).trans (boundaryPt_simplexPos _ v')) ?_ a)
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun q => by
    fin_cases q
    · exact (congrArg boundaryPos e.src_eq).symm
    · exact (hp.trans (congrArg boundaryPos e.tgt_eq).symm))

end One

/-- A family of cocones on the boundary of a simplex whose cocone at the first vertex is
universal extends to the simplex. -/
theorem exists_extension {V : CellMap k (∂Δ[n + 1] : SSet.{w + 2})} (hV : V.IsUnary)
    (D : CoconeFamily P V) {v₀ : (∂Δ[n + 1] : SSet.{w + 2}) _⦋0⦌} (hv : boundaryPos v₀ = 0)
    (hU : (D.cone v₀).IsUniversal) :
    ∃ V' : CellMap k (Δ[n + 1] : SSet.{w + 2}), V'.IsUnary ∧
      V'.comap (∂Δ[n + 1]).ι = V ∧
        ∃ D' : CoconeFamily P V', D'.comap (∂Δ[n + 1]).ι ≍ D := by
  obtain rfl : boundaryPt (Nat.le_add_left 1 n) 0 = v₀ :=
    (congrArg _ hv.symm).trans (boundaryPt_simplexPos _ v₀)
  cases n with
  | zero => exact exists_extension_one D hV hU
  | succ m => exact exists_extension_two D (Nat.le_add_left 2 m) hV hU

end CoconeFamily

end FactorizationHomology.Bridge

end
