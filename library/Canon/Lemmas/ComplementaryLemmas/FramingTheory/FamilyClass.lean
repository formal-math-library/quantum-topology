import Canon.DerivedGeometry.Descent
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Components of the spaces of families of points

The families of points of a right fibration over a fixed diagram of its base form a space.  This
file compares the components of these spaces: restriction along a map for which the right fibration
is local is bijective on components, as is evaluation at a terminal index, and a family over a
disjoint union of diagrams is a pair of families.

## Main definitions and results

* `ComplementaryLemmas.PointFamilies.familyClass q f hf`: the component of the family `f`.
* `ComplementaryLemmas.PointFamilies.pointClass q x hx`: the component of a point in its fibre.
* `familyClass_eq_of_isLocalAlong`, `exists_familyClass_comp_eq_of_isLocalAlong`: restriction along
  a map for which the right fibration is local.
* `familyClass_eq_of_pointClass_eq`, `exists_pointClass_app_eq`: evaluation at a cofinal vertex.
* `pointClass_source_eq`: the source of an edge over a given one is determined by its target.
* `exists_comp_eq_of_bijective`, `familyClass_eq_of_bijective`: families over disjoint unions.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.PointFamilies

variable {B X S T : SSet.{u}} (q : X ⟶ B) {v : T ⟶ B}

/-- The component of the family `f` of points of `X` over the diagram `v` of `B`, in the space of
all these families. -/
def familyClass (f : T ⟶ X) (hf : f ≫ q = v) : π₀ (mapOver v q) :=
  π₀.mk ⟨fst _ _ ≫ f, by rw [Category.assoc, hf]⟩

variable {q} {f f' : T ⟶ X} {hf : f ≫ q = v} {hf' : f' ≫ q = v}

/-- Every component contains a family. -/
theorem exists_familyClass_eq (z : π₀ (mapOver v q)) : ∃ (f : T ⟶ X) (hf : f ≫ q = v),
    familyClass q f hf = z := by
  obtain ⟨m, rfl⟩ := π₀.mk_surjective z
  have key : fst T Δ[0] ≫ lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ m.1,
    by rw [Category.assoc, m.2, lift_fst_assoc, Category.id_comp],
    congrArg π₀.mk (Subtype.ext ?_)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.1) key).trans (Category.id_comp _))

/-- The restriction of a family lies over the restricted diagram. -/
theorem comp_comp_eq (hf : f ≫ q = v) (g : S ⟶ T) {w : S ⟶ B} (hg : g ≫ v = w) :
    (g ≫ f) ≫ q = w := by
  rw [Category.assoc, hf, hg]

/-- Restriction of families, on components. -/
theorem mapπ₀_precomp_familyClass (g : S ⟶ T) {w : S ⟶ B} (hg : g ≫ v = w) :
    mapπ₀ (mapOver.precomp g hg q) (familyClass q f hf) =
      familyClass q (g ≫ f) (comp_comp_eq hf g hg) :=
  congrArg π₀.mk (Subtype.ext (whiskerRight_fst_assoc g Δ[0] f))

/-- Connected families have connected restrictions. -/
theorem familyClass_comp_eq (h : familyClass q f hf = familyClass q f' hf') (g : S ⟶ T)
    {w : S ⟶ B} (hg : g ≫ v = w) : familyClass q (g ≫ f) (comp_comp_eq hf g hg) =
      familyClass q (g ≫ f') (comp_comp_eq hf' g hg) :=
  (mapπ₀_precomp_familyClass g hg).symm.trans
    ((congrArg _ h).trans (mapπ₀_precomp_familyClass g hg))

theorem familyClass_congr (h : f = f') : familyClass q f hf = familyClass q f' hf' := by
  subst h
  rfl

theorem whiskerLeft_δ_one (T : SSet.{u}) :
    T ◁ (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = fst _ _ ≫ ι₀ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (by rw [whiskerLeft_snd, stdSimplex.δ_one_eq_const, comp_const, Category.assoc, ι₀_snd,
      comp_const])

theorem whiskerLeft_δ_zero (T : SSet.{u}) :
    T ◁ (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = fst _ _ ≫ ι₁ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (by rw [whiskerLeft_snd, stdSimplex.δ_zero_eq_const, comp_const, Category.assoc, ι₁_snd,
      comp_const])

/-- A path of families connects its ends. -/
theorem familyClass_eq_of_path (H : T ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = f')
    (hH : H ≫ q = fst _ _ ≫ v) : familyClass q f hf = familyClass q f' hf' := by
  subst h₀ h₁
  refine π₀.sound (Edge.mk (X := mapOver v q) (⟨H, hH⟩ : (mapOver v q).obj (op ⦋1⦌)) ?_ ?_)
  · exact Subtype.ext ((congrArg (· ≫ H) (whiskerLeft_δ_one T)).trans (Category.assoc _ _ _))
  · exact Subtype.ext ((congrArg (· ≫ H) (whiskerLeft_δ_zero T)).trans (Category.assoc _ _ _))

/-- Connected families of points of a right fibration are joined by a path. -/
theorem exists_path_of_familyClass_eq (hq : InfinityCat.IsRightFibration q)
    (h : familyClass q f hf = familyClass q f' hf') :
    ∃ H : T ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = f' ∧ H ≫ q = fst _ _ ≫ v := by
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq v
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  have key {a : T ⟶ X} {c : T ⟶ T ⊗ Δ[1]} (h : (fst T Δ[0] ≫ c) ≫ E.edge.1 = fst _ _ ≫ a) :
      c ≫ E.edge.1 = a := by
    have := congrArg (lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
    simpa using this
  refine ⟨E.edge.1, key ?_, key ?_, E.edge.2⟩
  · exact (congrArg (· ≫ E.edge.1) (whiskerLeft_δ_one T)).symm.trans
      (congrArg Subtype.val E.src_eq)
  · exact (congrArg (· ≫ E.edge.1) (whiskerLeft_δ_zero T)).symm.trans
      (congrArg Subtype.val E.tgt_eq)

/-- Restriction along a map for which the right fibration is local is bijective on components. -/
theorem bijective_mapπ₀_precomp_of_isLocalAlong (hq : InfinityCat.IsRightFibration q)
    {U U' : Over B} {g : U ⟶ U'} (hg : SSet.IsLocalAlong g (Over.mk q)) :
    Function.Bijective (mapπ₀ (mapOver.precomp g.left (Over.w g) q)) := by
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq U'.hom
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq U.hom
  have hE : InfinityCat.IsEquivalence (mapOver.precomp g.left (Over.w g) q) :=
    (isLocalAlong_iff_isEquivalence_precomp g (Over.mk q)).1 hg
  exact ((isEquivalence_iff_isWeakEquivalence _).1 hE).bijective_mapπ₀

/-- Families that are connected after restriction along a map for which the right fibration is local
are connected. -/
theorem familyClass_eq_of_isLocalAlong (hq : InfinityCat.IsRightFibration q) {U U' : Over B}
    {g : U ⟶ U'} (hg : SSet.IsLocalAlong g (Over.mk q)) {f f' : U'.left ⟶ X}
    {hf : f ≫ q = U'.hom} {hf' : f' ≫ q = U'.hom}
    (h : familyClass q (g.left ≫ f) (comp_comp_eq hf g.left (Over.w g)) =
      familyClass q (g.left ≫ f') (comp_comp_eq hf' g.left (Over.w g))) :
    familyClass q f hf = familyClass q f' hf' :=
  (bijective_mapπ₀_precomp_of_isLocalAlong hq hg).1
    ((mapπ₀_precomp_familyClass g.left (Over.w g)).trans
      (h.trans (mapπ₀_precomp_familyClass g.left (Over.w g)).symm))

/-- A family extends, up to a path, along a map for which the right fibration is local. -/
theorem exists_familyClass_comp_eq_of_isLocalAlong (hq : InfinityCat.IsRightFibration q)
    {U U' : Over B} {g : U ⟶ U'} (hg : SSet.IsLocalAlong g (Over.mk q)) (f : U.left ⟶ X)
    (hf : f ≫ q = U.hom) : ∃ (f' : U'.left ⟶ X) (hf' : f' ≫ q = U'.hom),
      familyClass q (g.left ≫ f') (comp_comp_eq hf' g.left (Over.w g)) = familyClass q f hf := by
  obtain ⟨z, hz⟩ := (bijective_mapπ₀_precomp_of_isLocalAlong hq hg).2 (familyClass q f hf)
  obtain ⟨f', hf', rfl⟩ := exists_familyClass_eq z
  exact ⟨f', hf', (mapπ₀_precomp_familyClass g.left (Over.w g)).symm.trans hz⟩

/-- Families that are connected after restriction along a cofinal map are connected. -/
theorem familyClass_eq_of_isCofinal (hq : InfinityCat.IsRightFibration q) {g : S ⟶ T}
    (hg : IsCofinal g) {w : S ⟶ B} (hw : g ≫ v = w)
    (h : familyClass q (g ≫ f) (comp_comp_eq hf g hw) =
      familyClass q (g ≫ f') (comp_comp_eq hf' g hw)) :
    familyClass q f hf = familyClass q f' hf' := by
  subst hw
  have hE := (FoundationalLemmas.Cofinal.isHomotopyEquivalence_precomp hg v hq).isWeakEquivalence
  exact hE.bijective_mapπ₀.1 ((mapπ₀_precomp_familyClass g rfl).trans
    (h.trans (mapπ₀_precomp_familyClass g rfl).symm))

/-- A family extends, up to a path, along a cofinal map. -/
theorem exists_familyClass_comp_eq_of_isCofinal (hq : InfinityCat.IsRightFibration q) {g : S ⟶ T}
    (hg : IsCofinal g) {w : S ⟶ B} (hw : g ≫ v = w) (f : S ⟶ X) (hf : f ≫ q = w) :
    ∃ (f' : T ⟶ X) (hf' : f' ≫ q = v),
      familyClass q (g ≫ f') (comp_comp_eq hf' g hw) = familyClass q f hf := by
  subst hw
  have hE := (FoundationalLemmas.Cofinal.isHomotopyEquivalence_precomp hg v hq).isWeakEquivalence
  obtain ⟨z, hz⟩ := hE.bijective_mapπ₀.2 (familyClass q f hf)
  obtain ⟨f', hf', rfl⟩ := exists_familyClass_eq z
  exact ⟨f', hf', (mapπ₀_precomp_familyClass g rfl).symm.trans hz⟩

/-- A vertex to which a simplicial set contracts is cofinal. -/
theorem isCofinal_const_of_contraction {k : T _⦋0⦌} {H : T ⊗ Δ[1] ⟶ T} (h₀ : ι₀ ≫ H = 𝟙 T)
    (h₁ : ι₁ ≫ H = SSet.const k) (h : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = SSet.const k) :
    IsCofinal (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T) := by
  refine isCofinal_of_retraction _ (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) H h₀ (by rw [h₁, comp_const]) ?_
  have e : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const k) (𝟙 Δ[1]) := by
    rw [comp_lift, Category.comp_id, comp_const]
    exact CartesianMonoidalCategory.hom_ext _ _ ((whiskerRight_fst _ _).trans
      ((comp_const _ _).trans (lift_fst _ _).symm)) ((whiskerRight_snd _ _).trans
        (lift_snd _ _).symm)
  rw [e, Category.assoc, h, comp_const, comp_const]

/-- A terminal object is cofinal. -/
theorem isCofinal_const_of_isTerminal {C : Type u} [Category.{v} C] {t : C} (ht : IsTerminal t) :
    IsCofinal (SSet.const (nerveEquiv.symm t) : (Δ[0] : SSet.{max u v}) ⟶ nerve C) :=
  let ⟨_, h₀, h₁, h⟩ := exists_nerve_contraction ht
  isCofinal_const_of_contraction h₀ h₁ h

/-- The end of an edge is cofinal. -/
theorem isCofinal_const_one :
    IsCofinal (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  isCofinal_const_of_contraction ι₀_supSquare ι₁_supSquare (lift_one_const_supSquare _)

/-- The component of the point `x` in the fibre over `b`. -/
def pointClass (q : X ⟶ B) {b : B _⦋0⦌} (x : X _⦋0⦌) (hx : q.app _ x = b) :
    π₀ (mapOver (SSet.const b : Δ[0] ⟶ B) q) :=
  familyClass q (SSet.const x) ((const_comp _ _).trans (congrArg SSet.const hx))

/-- The value of a family lies over the value of the diagram. -/
theorem app_app_eq (hf : f ≫ q = v) (k : T _⦋0⦌) : q.app _ (f.app _ k) = v.app _ k :=
  congrArg (fun φ => φ.app (op ⦋0⦌) k) hf

/-- The component of a value of a family is that of its restriction. -/
theorem pointClass_app (hf : f ≫ q = v) (k : T _⦋0⦌) : pointClass q (f.app _ k) (app_app_eq hf k) =
    familyClass q (SSet.const k ≫ f) (comp_comp_eq hf _ (const_comp k v)) :=
  familyClass_congr (const_comp k f).symm

/-- Connected families have connected values. -/
theorem pointClass_app_eq (h : familyClass q f hf = familyClass q f' hf') (k : T _⦋0⦌) :
    pointClass q (f.app _ k) (app_app_eq hf k) = pointClass q (f'.app _ k) (app_app_eq hf' k) :=
  (pointClass_app hf k).trans
    ((familyClass_comp_eq h _ (const_comp k v)).trans (pointClass_app hf' k).symm)

/-- Families are connected if their values at a cofinal vertex are. -/
theorem familyClass_eq_of_pointClass_eq (hq : InfinityCat.IsRightFibration q) {k : T _⦋0⦌}
    (hk : IsCofinal (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T))
    (h : pointClass q (f.app _ k) (app_app_eq hf k) =
      pointClass q (f'.app _ k) (app_app_eq hf' k)) :
    familyClass q f hf = familyClass q f' hf' :=
  familyClass_eq_of_isCofinal hq hk (const_comp k v)
    ((pointClass_app hf k).symm.trans (h.trans (pointClass_app hf' k)))

/-- Up to a path, every point over the value at a cofinal vertex is the value of a family. -/
theorem exists_pointClass_app_eq (hq : InfinityCat.IsRightFibration q) {k : T _⦋0⦌}
    (hk : IsCofinal (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T)) {x : X _⦋0⦌}
    (hx : q.app _ x = v.app _ k) : ∃ (f : T ⟶ X) (hf : f ≫ q = v),
      pointClass q (f.app _ k) (app_app_eq hf k) = pointClass q x hx :=
  let ⟨f, hf, h⟩ := exists_familyClass_comp_eq_of_isCofinal hq hk (const_comp k v) (SSet.const x)
    ((const_comp _ _).trans (congrArg SSet.const hx))
  ⟨f, hf, (pointClass_app hf k).trans h⟩

/-- Connected points of a fibre are joined by an edge. -/
theorem exists_edge_of_pointClass_eq (hq : InfinityCat.IsRightFibration q) {b : B _⦋0⦌}
    {x y : X _⦋0⦌} {hx : q.app _ x = b} {hy : q.app _ y = b}
    (h : pointClass q x hx = pointClass q y hy) : ∃ e : Edge x y, q.app _ e.edge = B.σ 0 b := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_path_of_familyClass_eq hq h
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) ?_ ?_, ?_⟩
  · exact (δ_one_component H k).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) k) h₀).trans
      (InfinityCat.const_app_vertex x k))
  · exact (δ_zero_component H k).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) k) h₁).trans
      (InfinityCat.const_app_vertex y k))
  · change q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, component_fst_comp,
      InfinityCat.const_app_vertex]

/-- Edges over the same edge of the base have connected sources if they have connected targets. -/
theorem pointClass_source_eq (hq : InfinityCat.IsRightFibration q) {b c : B _⦋0⦌} {w : Edge b c}
    {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (he : q.app _ e.edge = w.edge)
    (he' : q.app _ e'.edge = w.edge) {hx : q.app _ x = b} {hx' : q.app _ x' = b}
    {hy : q.app _ y = c} {hy' : q.app _ y' = c} (h : pointClass q y hy = pointClass q y' hy') :
    pointClass q x hx = pointClass q x' hx' := by
  have h₀ {Y : SSet.{u}} {a a' : Y _⦋0⦌} (e : Edge a a') :
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const a := by
    rw [← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      yonedaEquiv_symm_zero]
  have h₁ {Y : SSet.{u}} {a a' : Y _⦋0⦌} (e : Edge a a') :
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const a' := by
    rw [← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      yonedaEquiv_symm_zero]
  have hw {a a' : X _⦋0⦌} {e : Edge a a'} (he : q.app _ e.edge = w.edge) :
      SSet.yonedaEquiv.symm e.edge ≫ q = SSet.yonedaEquiv.symm w.edge :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he])
  have key : familyClass q _ (hw he) = familyClass q _ (hw he') :=
    familyClass_eq_of_isCofinal hq isCofinal_const_one (h₁ w)
      ((familyClass_congr (h₁ e)).trans (h.trans (familyClass_congr (h₁ e').symm)))
  exact (familyClass_congr (h₀ e).symm).trans
    ((familyClass_comp_eq key _ (h₀ w)).trans (familyClass_congr (h₀ e')))

section Sum

variable {T₁ T₂ : SSet.{u}} {k₁ : T₁ ⟶ T} {k₂ : T₂ ⟶ T}

/-- Maps out of a disjoint union are equal if they agree on the two parts. -/
theorem hom_ext_of_bijective (hk : ∀ n, Function.Bijective (Sum.elim (k₁.app n) (k₂.app n)))
    (h₁ : k₁ ≫ f = k₁ ≫ f') (h₂ : k₂ ≫ f = k₂ ≫ f') : f = f' := by
  ext n t
  obtain ⟨t | t, rfl⟩ := (hk n).2 t
  · exact congrArg (fun φ : T₁ ⟶ X => φ.app n t) h₁
  · exact congrArg (fun φ : T₂ ⟶ X => φ.app n t) h₂

/-- Maps on the two parts of a disjoint union form a map. -/
theorem exists_comp_eq_of_bijective
    (hk : ∀ n, Function.Bijective (Sum.elim (k₁.app n) (k₂.app n))) (f₁ : T₁ ⟶ X) (f₂ : T₂ ⟶ X) :
    ∃ f : T ⟶ X, k₁ ≫ f = f₁ ∧ k₂ ≫ f = f₂ := by
  let e (n) := Equiv.ofBijective _ (hk n)
  have he (n) (t) : (e n).symm (Sum.elim (k₁.app n) (k₂.app n) t) = t := (e n).symm_apply_apply t
  refine ⟨{ app := fun n => ↾fun t => Sum.elim (f₁.app n) (f₂.app n) ((e n).symm t)
            naturality := fun n m φ => ?_ }, ?_, ?_⟩
  · ext t
    obtain ⟨t | t, rfl⟩ := (hk n).2 t
    · change Sum.elim (f₁.app m) (f₂.app m) ((e m).symm (T.map φ (k₁.app n t))) =
        X.map φ (Sum.elim (f₁.app n) (f₂.app n) ((e n).symm (k₁.app n t)))
      rw [← NatTrans.naturality_apply k₁ φ t]
      exact (congrArg _ (he m (.inl _))).trans ((NatTrans.naturality_apply f₁ φ t).trans
        (congrArg (fun s => X.map φ (Sum.elim (f₁.app n) (f₂.app n) s)) (he n (.inl t))).symm)
    · change Sum.elim (f₁.app m) (f₂.app m) ((e m).symm (T.map φ (k₂.app n t))) =
        X.map φ (Sum.elim (f₁.app n) (f₂.app n) ((e n).symm (k₂.app n t)))
      rw [← NatTrans.naturality_apply k₂ φ t]
      exact (congrArg _ (he m (.inr _))).trans ((NatTrans.naturality_apply f₂ φ t).trans
        (congrArg (fun s => X.map φ (Sum.elim (f₁.app n) (f₂.app n) s)) (he n (.inr t))).symm)
  · ext n t
    exact congrArg (Sum.elim (f₁.app n) (f₂.app n)) (he n (.inl t))
  · ext n t
    exact congrArg (Sum.elim (f₁.app n) (f₂.app n)) (he n (.inr t))

/-- The product of a disjoint union with a simplicial set is a disjoint union. -/
theorem bijective_whiskerRight_app
    (hk : ∀ n, Function.Bijective (Sum.elim (k₁.app n) (k₂.app n))) (K : SSet.{u}) (n) :
    Function.Bijective (Sum.elim ((k₁ ▷ K).app n) ((k₂ ▷ K).app n)) := by
  refine ⟨?_, fun ⟨t, x⟩ => ?_⟩
  · rintro (⟨s, x⟩ | ⟨s, x⟩) (⟨t, y⟩ | ⟨t, y⟩) h
    · obtain rfl := congrArg Prod.snd h
      obtain rfl := Sum.inl_injective ((hk n).1 (congrArg Prod.fst h : k₁.app n s = k₁.app n t))
      rfl
    · exact absurd ((hk n).1 (a₁ := .inl s) (a₂ := .inr t) (congrArg Prod.fst h)) Sum.inl_ne_inr
    · exact absurd ((hk n).1 (a₁ := .inr s) (a₂ := .inl t) (congrArg Prod.fst h)) Sum.inr_ne_inl
    · obtain rfl := congrArg Prod.snd h
      obtain rfl := Sum.inr_injective ((hk n).1 (congrArg Prod.fst h : k₂.app n s = k₂.app n t))
      rfl
  · obtain ⟨t | t, rfl⟩ := (hk n).2 t
    · exact ⟨.inl (t, x), rfl⟩
    · exact ⟨.inr (t, x), rfl⟩

/-- Families over a disjoint union are connected if their restrictions to the parts are. -/
theorem familyClass_eq_of_bijective (hq : InfinityCat.IsRightFibration q)
    (hk : ∀ n, Function.Bijective (Sum.elim (k₁.app n) (k₂.app n)))
    (h₁ : familyClass q (k₁ ≫ f) (comp_comp_eq hf k₁ rfl) =
      familyClass q (k₁ ≫ f') (comp_comp_eq hf' k₁ rfl))
    (h₂ : familyClass q (k₂ ≫ f) (comp_comp_eq hf k₂ rfl) =
      familyClass q (k₂ ≫ f') (comp_comp_eq hf' k₂ rfl)) :
    familyClass q f hf = familyClass q f' hf' := by
  obtain ⟨H₁, a₁, b₁, c₁⟩ := exists_path_of_familyClass_eq hq h₁
  obtain ⟨H₂, a₂, b₂, c₂⟩ := exists_path_of_familyClass_eq hq h₂
  have hk' := bijective_whiskerRight_app hk Δ[1]
  obtain ⟨H, rfl, rfl⟩ := exists_comp_eq_of_bijective hk' H₁ H₂
  refine familyClass_eq_of_path H (hom_ext_of_bijective hk ?_ ?_) (hom_ext_of_bijective hk ?_ ?_)
    (hom_ext_of_bijective hk' ?_ ?_)
  · rw [← a₁, ι₀_comp_assoc]
  · rw [← a₂, ι₀_comp_assoc]
  · rw [← b₁, ι₁_comp_assoc]
  · rw [← b₂, ι₁_comp_assoc]
  · rw [← Category.assoc, c₁, whiskerRight_fst_assoc]
  · rw [← Category.assoc, c₂, whiskerRight_fst_assoc]

end Sum

end ComplementaryLemmas.PointFamilies
