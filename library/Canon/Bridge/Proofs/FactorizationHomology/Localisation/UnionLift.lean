/-
Cocones extended along a functor over whose images the objects have unions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Cocones extended along unions

Let `Φ` be a functor, continuous on morphisms, such that every object over the image of `M`
factors through the image of an object over `M` in a way that glues continuous families of maps to
images.  Then every cocone at `M` on the restriction of a functor on disks extends to a cocone at
the image of `M`.

* `DiskFunctor.UnionSystem`: the factorisations.
* `DiskFunctor.UnionSystem.exists_extension`: the extension, with its legs at the images.
-/

open CategoryTheory Set

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}
  (Φ : C ⥤ C') (M : C)

/-- A morphism to an image through which continuous families of maps to images glue, as soon as
one of them does so after a map of images. -/
structure IsUnionMap {D : C'} {K : C} (c : D ⟶ Φ.obj K) : Prop where
  cancel : ∀ {N : C} {a b : K ⟶ N}, c ≫ Φ.map a = c ≫ Φ.map b → a = b
  glue : ∀ {N : C} {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (φ : C(T, D ⟶ Φ.obj N)),
    (∃ (t : T) (N' : C) (h : N ⟶ N') (g : K ⟶ N'), c ≫ Φ.map g = φ t ≫ Φ.map h) →
      ∃ ψ : C(T, K ⟶ N), ∀ t, c ≫ Φ.map (ψ t) = φ t

/-- The objects over the image of `M` have unions over `M`. -/
structure UnionSystem (P : C → Prop) (P' : C' → Prop) : Prop where
  mono : ∀ {K : C}, P K → ∀ e : K ⟶ M, Mono (Φ.map e)
  injective : ∀ {K N : C} {a b : K ⟶ N}, Φ.map a = Φ.map b → a = b
  exists_map : ∀ {K K' : C}, P K → P K' → ∀ (e : K ⟶ M) (e' : K' ⟶ M) (a : Φ.obj K ⟶ Φ.obj K'),
    a ≫ Φ.map e' = Φ.map e → ∃ q : K ⟶ K', Φ.map q = a
  exists_union : ∀ (D : {D : C' // P' D}) (f : D.1 ⟶ Φ.obj M),
    ∃ (K : {K : C // P K}) (e : K.1 ⟶ M) (c : D.1 ⟶ Φ.obj K.1),
      IsUnionMap Φ c ∧ c ≫ Φ.map e = f

/-- Two conjugated morphisms compose to the conjugate of the composite. -/
theorem conj_comp_conj {A : Type*} [Category A] {a₀ a₁ a₂ b₀ b₁ b₂ : A} (e₀ : a₀ ≅ b₀)
    (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (φ : b₀ ⟶ b₁) (ψ : b₁ ⟶ b₂) :
    e₀.hom ≫ (φ ≫ ψ) ≫ e₂.inv = (e₀.hom ≫ φ ≫ e₁.inv) ≫ e₁.hom ≫ ψ ≫ e₂.inv := by
  simp

namespace UnionSystem

variable {Φ M} (U : UnionSystem Φ M P P') (hP : ∀ X, P X → P' (Φ.obj X))

section Union

variable (D : {D : C' // P' D}) (f : D.1 ⟶ Φ.obj M)

/-- The union of an object over the image. -/
def union : Σ K : {K : C // P K}, (K.1 ⟶ M) :=
  ⟨(U.exists_union D f).choose, (U.exists_union D f).choose_spec.choose⟩

/-- The morphism to the union. -/
def toUnion : D.1 ⟶ Φ.obj (U.union D f).1.1 :=
  (U.exists_union D f).choose_spec.choose_spec.choose

theorem isUnionMap_toUnion : IsUnionMap Φ (U.toUnion D f) :=
  (U.exists_union D f).choose_spec.choose_spec.choose_spec.1

theorem toUnion_comp : U.toUnion D f ≫ Φ.map (U.union D f).2 = f :=
  (U.exists_union D f).choose_spec.choose_spec.choose_spec.2

end Union

/-- The images are representatives of the objects over the image. -/
def representatives : Representatives P' (Φ.obj M) (Σ K : {K : C // P K}, (K.1 ⟶ M)) where
  obj p := comapObj Φ hP p.1
  incl p := Φ.map p.2
  mono p := U.mono p.1.2 p.2
  rep D f := U.union D f
  toRep D f := U.toUnion D f
  toRep_incl D f := U.toUnion_comp D f
  exists_repHom {D D'} a f' f w := by
    obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion D f).glue
      (ContinuousMap.const PUnit.{1} (a ≫ U.toUnion D' f'))
      ⟨PUnit.unit, M, (U.union D' f').2, (U.union D f).2, by
        rw [ContinuousMap.const_apply, Category.assoc, U.toUnion_comp, U.toUnion_comp, w]⟩
    refine ⟨Φ.map (ψ PUnit.unit), hψ PUnit.unit, ?_⟩
    rw [← Φ.map_comp]
    refine congrArg Φ.map ((U.isUnionMap_toUnion D f).cancel ?_)
    rw [Φ.map_comp, ← Category.assoc, hψ, ContinuousMap.const_apply, Category.assoc,
      U.toUnion_comp, U.toUnion_comp, w]

variable {F : DiskFunctor.{w, w + 1} hC' P'}
  {hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f} {E : Type uE} [Category.{vE} E]
  (G : (F.comap (hC := hC) Φ hΦ hP).PathCocone M E)

include U in
theorem exists_eq_map {i j : Σ K : {K : C // P K}, (K.1 ⟶ M)} (a : Φ.obj i.1.1 ⟶ Φ.obj j.1.1)
    (w : a ≫ Φ.map j.2 = Φ.map i.2) : ∃ q : i.1.1 ⟶ j.1.1, Φ.map q = a ∧ q ≫ j.2 = i.2 := by
  obtain ⟨q, rfl⟩ := U.exists_map i.1.2 j.1.2 i.2 j.2 a w
  exact ⟨q, rfl, U.injective ((Φ.map_comp q j.2).trans w)⟩

/-- The comparison of the legs at a morphism of images. -/
def imageCell {i j : Σ K : {K : C // P K}, (K.1 ⟶ M)} (a : Φ.obj i.1.1 ⟶ Φ.obj j.1.1)
    (q : i.1.1 ⟶ j.1.1) (ha : Φ.map q = a) (hq : q ≫ j.2 = i.2) :
    G.cocone.leg i.1 i.2 ≅
      (F.map (comapObj Φ hP i.1) (comapObj Φ hP j.1)).obj ⟨a⟩ ⋙ G.cocone.leg j.1 j.2 :=
  G.cocone.cell q j.2 i.2 hq ≪≫ eqToIso (congrArg
    (fun b => (F.map (comapObj Φ hP i.1) (comapObj Φ hP j.1)).obj ⟨b⟩ ⋙ G.cocone.leg j.1 j.2) ha)

/-- The cocone on the images. -/
def imageCocone : (U.representatives hP).Cocone F E where
  app p := G.cocone.leg p.1 p.2
  iso {i j} a w := imageCell hP G a (U.exists_eq_map a w).choose
    (U.exists_eq_map a w).choose_spec.1 (U.exists_eq_map a w).choose_spec.2
  iso_comp {i j l} a b c hc ha hb hc' x := by
    have hu : ∀ {i j : Σ K : {K : C // P K}, (K.1 ⟶ M)} (a : Φ.obj i.1.1 ⟶ Φ.obj j.1.1)
        {q q' : i.1.1 ⟶ j.1.1} (h : Φ.map q = a) (h' : Φ.map q' = a) (hq : q ≫ j.2 = i.2)
        (hq' : q' ≫ j.2 = i.2), imageCell hP G a q h hq = imageCell hP G a q' h' hq' :=
      fun {i j} a {q q'} h h' hq hq' => cell_unique G (U.injective (h.trans h'.symm)) h h'
    obtain ⟨qa, rfl, hqa⟩ := U.exists_eq_map a ha
    obtain ⟨qb, rfl, hqb⟩ := U.exists_eq_map b hb
    obtain ⟨qc, rfl, hqc⟩ := U.exists_eq_map c hc'
    have hq : qa ≫ qb = qc :=
      U.injective ((Φ.map_comp qa qb).trans hc)
    rw [hu _ (U.exists_eq_map _ ha).choose_spec.1 rfl _ hqa,
      hu _ (U.exists_eq_map _ hb).choose_spec.1 rfl _ hqb,
      hu _ (U.exists_eq_map _ hc').choose_spec.1 rfl _ hqc]
    exact Eq.trans (congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _))
      ((G.cocone.cell_comp qa qb qc l.2 j.2 i.2 hq hqb hqa hqc x).trans
        (congrArg (· ≫ _) (Category.comp_id _).symm))
where
  cell_unique {i j : Σ K : {K : C // P K}, (K.1 ⟶ M)} {a : Φ.obj i.1.1 ⟶ Φ.obj j.1.1}
      (G : (F.comap (hC := hC) Φ hΦ hP).PathCocone M E) {q q' : i.1.1 ⟶ j.1.1} (e : q = q')
      (h : Φ.map q = a) (h' : Φ.map q' = a) {hq : q ≫ j.2 = i.2} {hq' : q' ≫ j.2 = i.2} :
      imageCell hP G a q h hq = imageCell hP G a q' h' hq' := by
    subst e
    rfl

variable (S : F.SliceCocone (Φ.obj M) E)
  (i₀ : ((U.representatives hP).restriction F E).obj S ≅ U.imageCocone hP G)

/-- The leg at an image. -/
def legIso (K : {K : C // P K}) (e : K.1 ⟶ M) :
    S.leg (comapObj Φ hP K) (Φ.map e) ≅ G.cocone.leg K e where
  hom := i₀.hom.app ⟨K, e⟩
  inv := i₀.inv.app ⟨K, e⟩
  hom_inv_id := (Representatives.Cocone.comp_app i₀.hom i₀.inv ⟨K, e⟩).symm.trans
    (congrArg (fun m : Representatives.Cocone.Hom _ _ => m.app ⟨K, e⟩) i₀.hom_inv_id)
  inv_hom_id := (Representatives.Cocone.comp_app i₀.inv i₀.hom ⟨K, e⟩).symm.trans
    (congrArg (fun m : Representatives.Cocone.Hom _ _ => m.app ⟨K, e⟩) i₀.inv_hom_id)

theorem legIso_natural {K K' : {K : C // P K}} (q : K.1 ⟶ K'.1) {e : K.1 ⟶ M} {e' : K'.1 ⟶ M}
    (hq : q ≫ e' = e) (w : Φ.map q ≫ Φ.map e' = Φ.map e) (x : F.obj (comapObj Φ hP K)) :
    (S.cell (D := comapObj Φ hP K) (D' := comapObj Φ hP K') (Φ.map q) (Φ.map e') (Φ.map e)
          w).hom.app x ≫
        (U.legIso hP G S i₀ K' e').hom.app _ =
      (U.legIso hP G S i₀ K e).hom.app x ≫ (G.cocone.cell q e' e hq).hom.app x := by
  have h := NatTrans.congr_app (i₀.hom.comm (i := ⟨K, e⟩) (j := ⟨K', e'⟩) (Φ.map q) w) x
  refine Eq.trans h.symm (congrArg (_ ≫ ·) ?_)
  have hq' : (U.exists_eq_map (i := ⟨K, e⟩) (j := ⟨K', e'⟩) (Φ.map q) w).choose = q :=
    U.injective (U.exists_eq_map (i := ⟨K, e⟩) (j := ⟨K', e'⟩) (Φ.map q) w).choose_spec.1
  refine Eq.trans (congrArg (fun t => NatTrans.app (Iso.hom t) x)
    (imageCocone.cell_unique (i := ⟨K, e⟩) (j := ⟨K', e'⟩) hP G hq'
      (U.exists_eq_map (i := ⟨K, e⟩) (j := ⟨K', e'⟩) (Φ.map q) w).choose_spec.1 rfl
      (hq := (U.exists_eq_map (i := ⟨K, e⟩) (j := ⟨K', e'⟩) (Φ.map q) w).choose_spec.2)
      (hq' := hq))) ?_
  exact Category.comp_id _

/-- The action of a path at an image. -/
def imageMove (K : {K : C // P K}) {e e' : K.1 ⟶ M} (ε : Path e e') :
    S.leg (comapObj Φ hP K) (Φ.map e) ⟶ S.leg (comapObj Φ hP K) (Φ.map e') :=
  (U.legIso hP G S i₀ K e).hom ≫ G.action.move K ε ≫ (U.legIso hP G S i₀ K e').inv

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
theorem map_comp_eq {K K' : C} {q : K ⟶ K'} {e : K' ⟶ M} {d : K ⟶ M} (h : q ≫ e = d) :
    Φ.map q ≫ Φ.map e = Φ.map d :=
  (Φ.map_comp q e).symm.trans (congrArg Φ.map h)

theorem imageMove_natural {K K' : {K : C // P K}} (q : K.1 ⟶ K'.1) {e e' : K'.1 ⟶ M}
    (ε : Path e e') {d d' : K.1 ⟶ M} (h : q ≫ e = d) (h' : q ≫ e' = d') :
    S.push (X := comapObj Φ hP K) (D := comapObj Φ hP K') (Φ.map q) (U.imageMove hP G S i₀ K' ε)
        (map_comp_eq h) (map_comp_eq h') =
      U.imageMove hP G S i₀ K (pathPrecomp hC q ε h h') := by
  ext x
  refine Eq.trans ?_ (congrArg (fun φ : G.cocone.leg K d ⟶ G.cocone.leg K d' =>
    (U.legIso hP G S i₀ K d).hom.app x ≫ φ.app x ≫ (U.legIso hP G S i₀ K d').inv.app x)
      (G.action.move_precomp q ε h h').symm)
  exact conj_square ((S.cell _ _ _ (map_comp_eq h)).app x) ((S.cell _ _ _ (map_comp_eq h')).app x)
    ((U.legIso hP G S i₀ K' e).app _) ((U.legIso hP G S i₀ K' e').app _)
    ((U.legIso hP G S i₀ K d).app x) ((U.legIso hP G S i₀ K d').app x)
    ((G.cocone.cell q e d h).app x) ((G.cocone.cell q e' d' h').app x)
    (U.legIso_natural hP G S i₀ q h (map_comp_eq h) x)
    (U.legIso_natural hP G S i₀ q h' (map_comp_eq h') x)
where
  conj_square {A : Type uE} [Category.{vE} A] {a a' b b' c c' d d' : A} (s : a ≅ b) (s' : a' ≅ b')
      (l : b ≅ d) (l' : b' ≅ d') (m : a ≅ c) (m' : a' ≅ c') (g : c ≅ d) (g' : c' ≅ d') {μ : d ⟶ d'}
      (h : s.hom ≫ l.hom = m.hom ≫ g.hom) (h' : s'.hom ≫ l'.hom = m'.hom ≫ g'.hom) :
      s.hom ≫ (l.hom ≫ μ ≫ l'.inv) ≫ s'.inv = m.hom ≫ (g.hom ≫ μ ≫ g'.inv) ≫ m'.inv := by
    rw [← cancel_mono (s'.hom ≫ l'.hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% h, h']
    simp

theorem act_map {K K' : {K : C // P K}} {q q' : K.1 ⟶ K'.1} (α : Path q q') (e : K'.1 ⟶ M)
    {d d' : K.1 ⟶ M} (h : q ≫ e = d) (h' : q' ≫ e = d') :
    S.act (X := comapObj Φ hP K) (D := comapObj Φ hP K') (α.map (hΦ K.1 K'.1)) (Φ.map e)
        (map_comp_eq h) (map_comp_eq h') =
      U.imageMove hP G S i₀ K (pathPostcomp hC α e h h') := by
  ext x
  refine Eq.trans ?_ (congrArg (fun φ : G.cocone.leg K d ⟶ G.cocone.leg K d' =>
    (U.legIso hP G S i₀ K d).hom.app x ≫ φ.app x ≫ (U.legIso hP G S i₀ K d').inv.app x)
      (G.action.move_postcomp α e h h').symm)
  exact conj_nat ((S.cell _ _ _ (map_comp_eq h)).app x) ((S.cell _ _ _ (map_comp_eq h')).app x)
    ((U.legIso hP G S i₀ K' e).app _) ((U.legIso hP G S i₀ K' e).app _)
    ((U.legIso hP G S i₀ K d).app x) ((U.legIso hP G S i₀ K d').app x)
    ((G.cocone.cell q e d h).app x) ((G.cocone.cell q' e d' h').app x)
    (U.legIso_natural hP G S i₀ q h (map_comp_eq h) x)
    (U.legIso_natural hP G S i₀ q' h' (map_comp_eq h') x)
    ((U.legIso hP G S i₀ K' e).hom.naturality
      (((F.map (comapObj Φ hP K) (comapObj Φ hP K')).map (X := ⟨_⟩) (Y := ⟨_⟩)
        (Path.Homotopic.Quotient.mk (α.map (hΦ K.1 K'.1)))).app x))
where
  conj_nat {A : Type uE} [Category.{vE} A] {a a' b b' c c' d d' : A} (s : a ≅ b) (s' : a' ≅ b')
      (l : b ≅ d) (l' : b' ≅ d') (m : a ≅ c) (m' : a' ≅ c') (g : c ≅ d) (g' : c' ≅ d') {μ : d ⟶ d'}
      {ν : b ⟶ b'} (h : s.hom ≫ l.hom = m.hom ≫ g.hom) (h' : s'.hom ≫ l'.hom = m'.hom ≫ g'.hom)
      (hn : ν ≫ l'.hom = l.hom ≫ μ) :
      s.hom ≫ ν ≫ s'.inv = m.hom ≫ (g.hom ≫ μ ≫ g'.inv) ≫ m'.inv := by
    rw [← cancel_mono (s'.hom ≫ l'.hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hn, reassoc_of% h, h']
    simp

/-- A path of maps to the image is one of maps from the union. -/
theorem exists_unionPath {D : {D : C' // P' D}} {f g : D.1 ⟶ Φ.obj M} (γ : Path f g) :
    ∃ (e' : (U.union D f).1.1 ⟶ M) (ε : Path (U.union D f).2 e'),
      ∀ t, U.toUnion D f ≫ Φ.map (ε t) = γ t := by
  obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion D f).glue γ.toContinuousMap ⟨0, M, 𝟙 M,
    (U.union D f).2, by rw [Φ.map_id, Category.comp_id, U.toUnion_comp]; exact γ.source.symm⟩
  have h0 : ψ 0 = (U.union D f).2 := (U.isUnionMap_toUnion D f).cancel
    (((hψ 0).trans γ.source).trans (U.toUnion_comp D f).symm)
  exact ⟨ψ 1, { toFun := ψ, continuous_toFun := ψ.continuous, source' := h0, target' := rfl }, hψ⟩

theorem toUnion_comp_end (D : {D : C' // P' D}) {f g : D.1 ⟶ Φ.obj M} {γ : Path f g} {K : C} {c : D.1 ⟶ Φ.obj K}
    {e e' : K ⟶ M} {ε : Path e e'} (h : ∀ t, c ≫ Φ.map (ε t) = γ t) :
    c ≫ Φ.map e' = g := by
  simpa using h 1

/-- The action of a path, through the union. -/
def extMove (D : {D : C' // P' D}) {f g : D.1 ⟶ Φ.obj M} (γ : Path f g) :
    S.leg D f ⟶ S.leg D g :=
  S.push (D := comapObj Φ hP (U.union D f).1) (U.toUnion D f)
    (U.imageMove hP G S i₀ _ (U.exists_unionPath γ).choose_spec.choose) (U.toUnion_comp D f)
    (toUnion_comp_end D (U.exists_unionPath γ).choose_spec.choose_spec)

/-- The action may be computed through any factorisation of the path. -/
theorem extMove_eq (D : {D : C' // P' D}) {f g : D.1 ⟶ Φ.obj M} (γ : Path f g) {K : {K : C // P K}}
    (c : D.1 ⟶ Φ.obj K.1) {e e' : K.1 ⟶ M} (ε : Path e e') (h : ∀ t, c ≫ Φ.map (ε t) = γ t)
    (h₀ : c ≫ Φ.map e = f) (h₁ : c ≫ Φ.map e' = g) :
    U.extMove hP G S i₀ D γ =
      S.push (D := comapObj Φ hP K) c (U.imageMove hP G S i₀ K ε) h₀ h₁ := by
  obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion D f).glue (ContinuousMap.const PUnit.{1} c)
    ⟨PUnit.unit, M, e, (U.union D f).2, by rw [U.toUnion_comp]; exact h₀.symm⟩
  generalize hε' : (U.exists_unionPath γ).choose_spec.choose = ε'
  have hε : ∀ t, U.toUnion D f ≫ Φ.map (ε' t) = γ t :=
    hε' ▸ (U.exists_unionPath γ).choose_spec.choose_spec
  have hψ' : U.toUnion D f ≫ Φ.map (ψ PUnit.unit) = c := hψ _
  have key : ∀ t, ψ PUnit.unit ≫ ε t = ε' t := fun t => by
    refine (U.isUnionMap_toUnion D f).cancel ?_
    rw [Φ.map_comp, ← Category.assoc, hψ', h t, hε t]
  have k₀ : ψ PUnit.unit ≫ e = (U.union D f).2 := by simpa using key 0
  have k₁ : ψ PUnit.unit ≫ e' = (U.exists_unionPath γ).choose := by simpa using key 1
  obtain rfl : ε' = pathPrecomp hC (ψ PUnit.unit) ε k₀ k₁ :=
    Path.ext (funext fun t => (key t).symm)
  rw [extMove, hε', ← U.imageMove_natural hP G S i₀ (ψ PUnit.unit) ε k₀ k₁]
  exact S.push_push (Y := D) (X := comapObj Φ hP (U.union D f).1) (D := comapObj Φ hP K) _ _ c
    hψ' _ _ _ _ _ _ _

/-- The action of the path classes of maps to the image. -/
def extAction : S.PathAction where
  move := U.extMove hP G S i₀
  move_congr D {f g γ γ'} hh := by
    obtain ⟨H⟩ := hh
    obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion D f).glue H.toContinuousMap ⟨(0, 0), M, 𝟙 M,
      (U.union D f).2, by
        rw [Φ.map_id, Category.comp_id, U.toUnion_comp]
        exact ((H.apply_zero 0).trans γ.source).symm⟩
    obtain ⟨e', ε, hε⟩ := U.exists_unionPath γ
    obtain ⟨e'', ε', hε'⟩ := U.exists_unionPath γ'
    have hc := U.isUnionMap_toUnion D f
    obtain rfl : e' = e'' :=
      hc.cancel ((toUnion_comp_end D hε).trans (toUnion_comp_end D hε').symm)
    have heq : ∀ z t, H z = t → ∀ a, U.toUnion D f ≫ Φ.map a = t → ψ z = a :=
      fun z t hz a ha => hc.cancel (((hψ z).trans hz).trans ha.symm)
    have hom : Path.Homotopic ε ε' := ⟨
      { toFun := ψ
        continuous_toFun := ψ.continuous
        map_zero_left := fun t => heq _ _ (H.apply_zero t) _ (hε t)
        map_one_left := fun t => heq _ _ (H.apply_one t) _ (hε' t)
        prop' := fun s t ht => heq _ _ (H.eq_fst s ht) _ (hε t) }⟩
    rw [U.extMove_eq hP G S i₀ D γ _ ε hε (U.toUnion_comp D f) (toUnion_comp_end D hε),
      U.extMove_eq hP G S i₀ D γ' _ ε' hε' (U.toUnion_comp D f) (toUnion_comp_end D hε')]
    unfold imageMove
    rw [G.action.move_congr _ hom]
  move_refl D f := by
    rw [U.extMove_eq hP G S i₀ D (Path.refl f) _ (Path.refl (U.union D f).2)
      (fun t => U.toUnion_comp D f) (U.toUnion_comp D f) (U.toUnion_comp D f), imageMove,
      G.action.move_refl]
    exact (congrArg (fun φ => S.push (X := D) (D := comapObj Φ hP (U.union D f).1) (U.toUnion D f)
      φ (U.toUnion_comp D f) (U.toUnion_comp D f))
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _))).trans (S.push_id _ _ _)
  move_trans D {f g h} γ γ' := by
    obtain ⟨e', ε, hε⟩ := U.exists_unionPath γ
    have hg := toUnion_comp_end D hε
    obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion D f).glue γ'.toContinuousMap ⟨0, M, 𝟙 M, e', by
      rw [Φ.map_id, Category.comp_id, hg]
      exact γ'.source.symm⟩
    have hs : ψ 0 = e' := (U.isUnionMap_toUnion D f).cancel
      (((hψ 0).trans γ'.source).trans hg.symm)
    let ε₂ : Path e' (ψ 1) :=
      { toFun := ψ, continuous_toFun := ψ.continuous, source' := hs, target' := rfl }
    have hh : U.toUnion D f ≫ Φ.map (ψ 1) = h := (hψ 1).trans γ'.target
    rw [U.extMove_eq hP G S i₀ D γ _ ε hε (U.toUnion_comp D f) hg,
      U.extMove_eq hP G S i₀ D γ' _ ε₂ hψ hg hh,
      U.extMove_eq hP G S i₀ D (γ.trans γ') _ (ε.trans ε₂) (fun t => by
        simp only [Path.trans_apply]
        split_ifs
        · exact hε _
        · exact hψ _) (U.toUnion_comp D f) hh,
      ← S.push_comp]
    congr 1
    unfold imageMove
    rw [G.action.move_trans]
    exact conj_comp_conj (U.legIso hP G S i₀ _ _) (U.legIso hP G S i₀ _ _) (U.legIso hP G S i₀ _ _) _ _
  move_postcomp {X D a a'} α f {h h'} w w' := by
    obtain ⟨ψ, hψ⟩ := (U.isUnionMap_toUnion X h).glue
      ⟨fun t => α t ≫ U.toUnion D f, (hC' _ _ _).comp (α.continuous.prodMk continuous_const)⟩
      ⟨0, M, (U.union D f).2, (U.union X h).2, by
        rw [U.toUnion_comp]
        exact ((congrArg (· ≫ _) (congrArg (· ≫ _) α.source)).trans ((Category.assoc _ _ _).trans
          ((congrArg (a ≫ ·) (U.toUnion_comp D f)).trans w))).symm⟩
    let jp : Path (ψ 0) (ψ 1) :=
      { toFun := ψ, continuous_toFun := ψ.continuous, source' := rfl, target' := rfl }
    have hψ' : ∀ t, U.toUnion X h ≫ Φ.map (ψ t) = α t ≫ U.toUnion D f := hψ
    have hc₀ : U.toUnion X h ≫ Φ.map (ψ 0) = a ≫ U.toUnion D f := by simpa using hψ' 0
    have hc₁ : U.toUnion X h ≫ Φ.map (ψ 1) = a' ≫ U.toUnion D f := by simpa using hψ' 1
    have hstep : ∀ t, U.toUnion X h ≫ Φ.map (ψ t ≫ (U.union D f).2) = α t ≫ f := fun t => by
      rw [Φ.map_comp, ← Category.assoc, hψ' t, Category.assoc, U.toUnion_comp]
    rw [U.extMove_eq hP G S i₀ X (pathPostcomp hC' α f w w') (U.toUnion X h)
        (pathPostcomp hC jp (U.union D f).2 rfl rfl) hstep
        (by simpa [w] using hstep 0) (by simpa [w'] using hstep 1),
      ← U.act_map hP G S i₀ jp (U.union D f).2 rfl rfl]
    refine (S.push_act (X := X) (D := comapObj Φ hP (U.union X h).1)
      (D' := comapObj Φ hP (U.union D f).1) (U.toUnion X h) (jp.map (hΦ _ _)) _ _ _ hc₀
      hc₁ _ _ (by rw [Category.assoc, U.toUnion_comp, w])
      (by rw [Category.assoc, U.toUnion_comp, w'])).trans ?_
    exact (S.act_eq_of_eq _ (pathPostcomp hC' α (U.toUnion D f) rfl rfl) (fun t => hψ t)
        _ _ _ _ _).trans
      (S.act_postcomp (X := X) (D := D) (D' := comapObj Φ hP (U.union D f).1) α (U.toUnion D f) _ f
        (U.toUnion_comp D f) rfl rfl w w' (by rw [Category.assoc, U.toUnion_comp, w])
        (by rw [Category.assoc, U.toUnion_comp, w']))
  move_precomp {X D} a {f f'} γ {h h'} w w' := by
    obtain ⟨e', ε, hε⟩ := U.exists_unionPath γ
    have hf' := toUnion_comp_end D hε
    rw [U.extMove_eq hP G S i₀ X _ (a ≫ U.toUnion D f) ε
        (fun t => by rw [Category.assoc, hε]; rfl)
        (by rw [Category.assoc, U.toUnion_comp, w]) (by rw [Category.assoc, hf', w']),
      U.extMove_eq hP G S i₀ D γ _ ε hε (U.toUnion_comp D f) hf']
    exact (S.push_push (Y := X) (X := D) (D := comapObj Φ hP (U.union D f).1) a (U.toUnion D f)
      _ rfl _ _ _ _ _ _ _).symm


include U in
/-- Every cocone at `M` on the restriction extends to one at the image. -/
theorem exists_extension :
    ∃ (L : F.PathCocone (Φ.obj M) E)
      (e : ∀ (K : {K : C // P K}) (d : K.1 ⟶ M),
        L.cocone.leg (comapObj Φ hP K) (Φ.map d) ≅ G.cocone.leg K d),
      ∀ {K K' : {K : C // P K}} (q : K.1 ⟶ K'.1) (d' : K'.1 ⟶ M) (d : K.1 ⟶ M) (hq : q ≫ d' = d)
        (x : F.obj (comapObj Φ hP K)),
        (L.cocone.cell (D := comapObj Φ hP K) (D' := comapObj Φ hP K') (Φ.map q) (Φ.map d')
              (Φ.map d) (map_comp_eq hq)).hom.app x ≫
            (e K' d').hom.app _ =
          (e K d).hom.app x ≫ (G.cocone.cell q d' d hq).hom.app x := by
  let S := ((U.representatives hP).restriction F E).objPreimage (U.imageCocone hP G)
  let i₀ := ((U.representatives hP).restriction F E).objObjPreimageIso (U.imageCocone hP G)
  exact ⟨⟨S, U.extAction hP G S i₀⟩, U.legIso hP G S i₀,
    fun q d' d hq x => U.legIso_natural hP G S i₀ q hq _ x⟩

end UnionSystem

end FactorizationHomology.Bridge.DiskFunctor

end
