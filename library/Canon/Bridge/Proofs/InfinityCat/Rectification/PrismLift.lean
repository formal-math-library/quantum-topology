/-
Slice sections over a prism from a simplex of the relative nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Prism
import Canon.Bridge.Proofs.InfinityCat.Rectification.RelativeFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PrismExtension

/-!
# Slice sections over a prism

A map from the boundary of a simplex to the simplices with slice sections and a simplex of the
relative nerve extending its image give a slice section on the arrows out of the boundary and of
the time `1` of the prism of the chain, and hence, for a coCartesian fibration, one on the arrows
out of the whole prism: a simplex with a slice section and a family of homotopies from its last
component to the given one, constant over the boundary.

## Main results

* `InfinityCat.Rectification.exists_prismSection`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

open Canon.RelativeNerve

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- Transporting a composite and back. -/
theorem conj_eqToHom {a a' a'' m t t' : I} (φ : a'' ⟶ m) (ψ : m ⟶ t) (e : a = a'')
    (e' : a = a') (e'' : a' = a'') (r : t = t') (r' : t' = t) :
    eqToHom e ≫ φ ≫ ψ = eqToHom e' ≫ (eqToHom e'' ≫ φ ≫ ψ ≫ eqToHom r) ≫ eqToHom r' := by
  subst e' e'' r
  simp

/-- Composing steps of a chain through a vertex. -/
theorem step_through {k : ℕ} (b : ComposableArrows I k) {a₀ a a' : Fin (k + 1)} (h : a₀ ≤ a)
    (h' : a ≤ a') {t : I} (φ : b.obj a' ⟶ t) (e : b.obj a = b.obj a) :
    (b.map (homOfLE h) ≫ eqToHom e) ≫ b.map (homOfLE h') ≫ φ =
      𝟙 _ ≫ b.map (homOfLE (h.trans h')) ≫ φ ≫ 𝟙 _ := by
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [← b.map_comp_assoc]
  rfl

/-- A step of a chain from a vertex to itself. -/
theorem step_self {k : ℕ} (b : ComposableArrows I k) {a : Fin (k + 1)} (h : a ≤ a) {m t : I}
    (φ : m ⟶ t) (e e' : b.obj a = m) (r : t = t) :
    (b.map (homOfLE h) ≫ eqToHom e) ≫ φ = eqToHom e' ≫ φ ≫ eqToHom r := by
  subst e
  show (b.map (𝟙 a) ≫ _) ≫ φ = _
  simp

/-- A trivial step of a chain, followed by an identity. -/
theorem step_id {k : ℕ} (b : ComposableArrows I k) {a a' : Fin (k + 1)} (h : a ≤ a') (hh : a = a')
    {m n : I} (e : b.obj a' = m) (e' : b.obj a = n) (e'' : n = m) :
    (b.map (homOfLE h) ≫ eqToHom e) ≫ 𝟙 m = eqToHom e' ≫ 𝟙 n ≫ eqToHom e'' := by
  subst hh e e'
  show (b.map (𝟙 a) ≫ _) ≫ _ = _
  simp

/-- A step of a chain between equal vertices is trivial. -/
theorem map_homOfLE_eq {k : ℕ} (b : ComposableArrows I k) {a a' : Fin (k + 1)} (h : a ≤ a')
    (e : a = a') : b.map (homOfLE h) = eqToHom (congrArg b.obj e) := by
  subst e
  exact b.map_id a

/-- Pushing a chain to the last object of a longer chain through its own last object. -/
theorem map_last_comp {k d : ℕ} (b : ComposableArrows I k) (r : Fin (d + 1) →o Fin (k + 1))
    {F : ComposableArrows I d} (e : F = b.whiskerLeft r.monotone.functor) (l : Fin (d + 1))
    {t : I} (φ : b.obj (Fin.last k) ⟶ t) :
    F.map (homOfLE (Fin.le_last l)) ≫ eqToHom (Functor.congr_obj e (Fin.last d)) ≫
        b.map (homOfLE (Fin.le_last (r (Fin.last d)))) ≫ φ =
      eqToHom (Functor.congr_obj e l) ≫ b.map (homOfLE (Fin.le_last (r l))) ≫ φ := by
  subst e
  show b.map (homOfLE _) ≫ 𝟙 _ ≫ b.map (homOfLE _) ≫ φ = 𝟙 _ ≫ b.map (homOfLE _) ≫ φ
  rw [Category.id_comp, Category.id_comp, ← b.map_comp_assoc]
  rfl

/-- A step of a chain to a vertex equal to the last one. -/
theorem step_to_last {k : ℕ} (b : ComposableArrows I k) {a₀ a : Fin (k + 1)} (h : a₀ ≤ a)
    (e : a = Fin.last k) {m t : I} (φ : m ⟶ t) (e' : b.obj (Fin.last k) = m)
    (e'' : b.obj a = m) :
    𝟙 _ ≫ b.map (homOfLE (Fin.le_last a₀)) ≫ (eqToHom e' ≫ φ) ≫ 𝟙 _ =
      (b.map (homOfLE h) ≫ eqToHom e'') ≫ φ := by
  subst e e'
  simp

/-- Chains of arrows out of one object with equal targets and arrows give equal chains. -/
theorem underChain_congr {i : I} {d : ℕ} {c c' : ComposableArrows (Arrow I) d}
    (h : (Functor.const _).obj i = c ⋙ Arrow.leftFunc)
    (h' : (Functor.const _).obj i = c' ⋙ Arrow.leftFunc)
    (hr : c ⋙ Arrow.rightFunc = c' ⋙ Arrow.rightFunc)
    (hh : ∀ l, (c.obj l).hom = eqToHom (Functor.congr_obj (h.symm.trans h') l) ≫
      (c'.obj l).hom ≫ eqToHom (Functor.congr_obj hr l).symm) :
    underChain c h = underChain c' h' := by
  obtain rfl : c = c' := chain_ext (h.symm.trans h') hr hh
  rfl

/-- The chain at a last vertex is constant. -/
theorem whiskerLeft_eq_const {k d : ℕ} (b : ComposableArrows I k) (m : Fin (d + 1) →o Fin (k + 1))
    (hm : ∀ l, m l = Fin.last k) :
    (Functor.const _).obj (b.obj (Fin.last k)) = b.whiskerLeft m.monotone.functor := by
  refine CategoryTheory.Functor.ext (fun l => (congrArg b.obj (hm l)).symm) fun l l' g => ?_
  refine Eq.trans ?_ (congrArg (fun φ => eqToHom (congrArg b.obj (hm l)).symm ≫ φ ≫
    eqToHom (congrArg b.obj (hm l'))) (map_homOfLE_eq b (m.monotone (leOfHom g))
      ((hm l).trans (hm l').symm))).symm
  simp

/-- Equal simplices of the relative nerve take equal values at their last objects. -/
theorem lastComponent_congr {d : ℕ} {s t : Simplex (straighten p) d} (e : s = t)
    {Δ : SimplexCategoryᵒᵖ} (β : (Δ[d] : SSet.{u}).obj Δ)
    (c : ComposableArrows (Arrow I) Δ.unop.len)
    (h : (Functor.const _).obj (s.base.obj (Fin.last d)) = c ⋙ Arrow.leftFunc) (h') :
    (s.fibre (Fin.last d)).1.app Δ (β, underChain c h) =
      (t.fibre (Fin.last d)).1.app Δ (β, underChain c h') := by
  subst e
  rfl

variable {k : ℕ} (b : (∂Δ[k] : SSet.{u}) ⟶ elements p)
  (y : Simplex (straighten p) k)
  (hb : b ≫ elementsToRelativeNerve p =
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k⦌)))

include hb

/-- The chains of the given map are those of the simplex. -/
theorem boundary_base : b ≫ elementsBase p =
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm y.base := by
  rw [← elementsToRelativeNerve_base, ← Category.assoc, hb, Category.assoc]
  rfl

/-- The last component of the simplex over the boundary consists of the given slice sections. -/
theorem top_eq_glue {Δ : SimplexCategoryᵒᵖ}
    (x : (∂Δ[k] : SSet.{u}).obj Δ)
    (c : ComposableArrows (Under (y.base.obj (Fin.last k))) Δ.unop.len)
    (C₀ : ComposableArrows (Arrow I) Δ.unop.len)
    (hl : y.base.whiskerLeft (stdSimplex.asOrderHom x.1).monotone.functor = C₀ ⋙ Arrow.leftFunc)
    (hr : c ⋙ Under.forget _ = C₀ ⋙ Arrow.rightFunc)
    (hh : ∀ l, (C₀.obj l).hom = eqToHom (Functor.congr_obj hl l).symm ≫
      y.base.map (homOfLE (Fin.le_last _)) ≫ (c.obj l).hom ≫ eqToHom (Functor.congr_obj hr l))
    (h₀) :
    (y.fibre (Fin.last k)).1.app Δ (x.1, c) =
      (glueSection b (boundary_base b y hb)).app Δ ⟨(x, C₀), h₀⟩ := by
  obtain ⟨⟨d⟩⟩ := Δ
  let f : (⦋d⦌ : SimplexCategory) ⟶ ⦋k⦌ := stdSimplex.objEquiv x.1
  let j : Fin (k + 1) := f.toOrderHom (Fin.last d)
  let c₁ : ComposableArrows (Arrow I) d :=
    (c ⋙ Under.map (y.base.map (homOfLE (Fin.le_last j)))) ⋙ underArrow (y.base.obj j)
  have hs : (elementsToRelativeNerve p).app (op ⦋d⦌) (b.app _ x) = y.pull f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋d⦌)) x
  have hj : (b.app (op ⦋d⦌) x).base.obj (Fin.last d) = y.base.obj j :=
    congrArg (fun s : Simplex (straighten p) d => s.base.obj (Fin.last d)) hs
  have hc₁ : (Functor.const _).obj ((b.app (op ⦋d⦌) x).base.obj (Fin.last d)) =
      c₁ ⋙ Arrow.leftFunc :=
    congrArg (Functor.const (Fin (d + 1))).obj hj
  have e₁ : (y.fibre (Fin.last k)).1.app (op ⦋d⦌) (x.1, c) =
      (y.fibre j).1.app (op ⦋d⦌) ((SSet.stdSimplex.map (initialRestrict f (Fin.last d))).app _
        (genericSimplex (op ⦋d⦌)), c ⋙ Under.map (y.base.map (homOfLE (Fin.le_last j)))) := by
    have h := congrArg (fun r : (straightenObj p (y.base.obj (Fin.last k))).obj (op ⦋(j : ℕ)⦌) =>
      r.1.app (op ⦋d⦌) ((SSet.stdSimplex.map (initialRestrict f (Fin.last d))).app _
        (genericSimplex (op ⦋d⦌)), c)) (y.compat j (Fin.last k) (Fin.le_last j))
    refine Eq.trans ?_ h.symm
    refine congrArg ((y.fibre (Fin.last k)).1.app (op ⦋d⦌)) (Prod.ext ?_ rfl)
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  refine e₁.trans ?_
  refine ((congrArg (fun a => (y.fibre j).1.app (op ⦋d⦌) (_, a))
    (underChain_underArrow (c ⋙ Under.map (y.base.map (homOfLE (Fin.le_last j)))) rfl)).symm.trans
      ?_)
  refine (lastComponent_congr hs (genericSimplex (op ⦋d⦌)) c₁ hc₁ rfl).symm.trans ?_
  refine congrArg ((b.app (op ⦋d⦌) x).sect.app (op ⦋d⦌)) (Subtype.ext (Prod.ext ?_ ?_))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  have hbase : (b.app (op ⦋d⦌) x).base = C₀ ⋙ Arrow.leftFunc :=
    (congrArg Simplex.base hs).trans hl
  refine chain_ext hbase hr fun l => ?_
  refine (map_last_comp y.base f.toOrderHom (congrArg Simplex.base hs) l (c.obj l).hom).trans ?_
  rw [hh l]
  exact conj_eqToHom _ _ _ _ _ _ _

omit hb in
/-- The boundary and the time `1` of a prism. -/
def prismPart (k : ℕ) : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).preimage (fst _ _) ⊔
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l = 1}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }

omit hb in
/-- At time `1` the vertices under the prism are the last. -/
theorem prismMonotone_eq_last {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).obj Δ}
    (hz : ∀ l, stdSimplex.asOrderHom z.2 l = 1) (l : Fin (Δ.unop.len + 1)) :
    prismMonotone z l = Fin.last k := by
  show prismVertex (stdSimplex.asOrderHom z.2 l) _ = _
  rw [hz l]
  rfl

omit hb in
/-- A slice section on the arrows out of the boundary and the time `1` of the prism, given on
the boundary and by the last component of the simplex. -/
theorem exists_prismPartSection (hb : b ≫ elementsToRelativeNerve p =
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k⦌))) :
    ∃ s' : (arrOver ((prismPart k).ι ≫ prismBase y.base) : SSet.{u}) ⟶ C,
      IsSliceSection p ((prismPart k).ι ≫ prismBase y.base) s' ∧
      (∀ Δ (x : (∂Δ[k] : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ)
          (c : ComposableArrows (Arrow I) Δ.unop.len) (hm hc h),
        s'.app Δ ⟨(⟨(x.1, e), hm⟩, c), hc⟩ = (glueSection b (boundary_base b y hb)).app Δ
          ⟨(x, reSource c (toSources y.base (x.1, e) c h)), rfl⟩) ∧
      ∀ Δ (z : ((prismPart k : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).Subcomplex) : SSet.{u}).obj Δ)
          (c : ComposableArrows (Under (y.base.obj (Fin.last k))) Δ.unop.len) (hc),
        s'.app Δ ⟨(z, reSource (c ⋙ underArrow _) (toLast y.base z.1 c)), hc⟩ =
          (y.fibre (Fin.last k)).1.app Δ (z.1.1, c) := by
  let Z := prismPart.{u} k
  let a' := Z.ι ≫ prismBase y.base
  let R : SSet.{u} := (arrOver a' : SSet.{u})
  let P : R.Subcomplex :=
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).preimage (baseMap a' ≫ Z.ι ≫ fst _ _)
  let T : R.Subcomplex :=
    { obj := fun Δ => {z | ∀ l, stdSimplex.asOrderHom z.1.1.1.2 l = 1}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let onP : (P : SSet.{u}) ⟶
      (arrOver ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm y.base) :
        SSet.{u}) :=
    { app := fun _ => ↾fun w => ⟨(⟨w.1.1.1.1.1, w.2⟩,
        reSource w.1.1.2 (toSources y.base w.1.1.1.1 w.1.1.2 w.1.2)), rfl⟩
      naturality := fun _ _ _ => rfl }
  have hT : ∀ {Δ} (w : (T : SSet.{u}).obj Δ),
      (Functor.const _).obj (y.base.obj (Fin.last k)) = w.1.1.2 ⋙ Arrow.leftFunc := fun w =>
    (whiskerLeft_eq_const y.base _ (prismMonotone_eq_last (z := w.1.1.1.1) w.2)).trans w.1.2
  let onT : (T : SSet.{u}) ⟶ (Δ[k] : SSet.{u}) ⊗ nerve (Under (y.base.obj (Fin.last k))) :=
    { app := fun _ => ↾fun w => (w.1.1.1.1.1, underChain w.1.1.2 (hT w))
      naturality := fun _ _ _ => rfl }
  have hPT : ∀ Δ (w : R.obj Δ), w ∈ (P ⊔ T).obj Δ := fun _ w => w.1.1.2
  obtain ⟨F, hFP, hFT⟩ := exists_glue P T ⊤ (fun Δ w _ => hPT Δ w)
    (onP ≫ glueSection b (boundary_base b y hb)) (onT ≫ (y.fibre (Fin.last k)).1)
    (fun Δ w hwP hwT => by
      refine (top_eq_glue b y hb ⟨w.1.1.1.1, hwP⟩ (underChain w.1.2 (hT ⟨w, hwT⟩))
        (reSource w.1.2 (toSources y.base w.1.1.1 w.1.2 w.2)) rfl rfl (fun l => ?_) rfl).symm
      show (y.base.map (homOfLE _) ≫ eqToHom _) ≫ (w.1.2.obj l).hom =
        𝟙 _ ≫ y.base.map (homOfLE _) ≫ (eqToHom _ ≫ (w.1.2.obj l).hom) ≫ 𝟙 _
      exact (step_to_last y.base _ (prismMonotone_eq_last (z := w.1.1.1) hwT l) _ _ _).symm)
  let incl : R ⟶ ((⊤ : R.Subcomplex) : SSet.{u}) :=
    { app := fun _ => ↾fun w => ⟨w, trivial⟩
      naturality := fun _ _ _ => rfl }
  refine ⟨incl ≫ F, ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun w => ?_),
    fun e he => ?_⟩, fun Δ x e c hm hc h => ?_, fun Δ z c hc => ?_⟩
  · show p.app Δ (F.app Δ ⟨w, trivial⟩) = _
    rcases hPT Δ w with hw | hw
    · refine (congrArg (p.app Δ) (hFP Δ w trivial hw)).trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (isSliceSection_glueSection b (boundary_base b y hb)).1 Δ) _
    · refine (congrArg (p.app Δ) (hFT Δ w trivial hw)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (y.fibre (Fin.last k)).2.1 Δ) _
  · obtain ⟨v, hv⟩ := he
    have hv' : e.1.1.1.1 = (Δ[k] : SSet.{u}).σ 0 v.1.1 :=
      congrArg (fun r : (Z : SSet.{u}) _⦋1⦌ => r.1.1) hv
    show IsCoCartesianEdge p (F.app _ ⟨e, trivial⟩)
    rcases hPT _ e with hw | hw
    · refine (congrArg (IsCoCartesianEdge p) (hFP _ e trivial hw)).mpr ?_
      refine (isSliceSection_glueSection b (boundary_base b y hb)).2 _ ⟨⟨v.1.1, ?_⟩, ?_⟩
      · have h := (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).map (SimplexCategory.δ (1 : Fin 2)).op
          (show e.1.1.1.1 ∈ _ from hw)
        rw [hv'] at h
        have h' : (Δ[k] : SSet.{u}).δ 1 ((Δ[k] : SSet.{u}).σ 0 v.1.1) = v.1.1 :=
          δ_comp_σ_succ_apply (i := 0) _
        exact h' ▸ h
      · exact Subtype.ext hv'
    · refine (congrArg (IsCoCartesianEdge p) (hFT _ e trivial hw)).mpr ?_
      show IsCoCartesianEdge p ((y.fibre (Fin.last k)).1.app _ (e.1.1.1.1, _))
      rw [hv']
      exact (y.fibre (Fin.last k)).2.2 _ _
  · exact (hFP Δ ⟨(⟨(x.1, e), hm⟩, c), hc⟩ trivial x.2).trans rfl
  · show F.app Δ ⟨_, trivial⟩ = _
    rcases z.2 with hz | hz
    · refine (hFP Δ _ trivial hz).trans (top_eq_glue b y hb ⟨z.1.1, hz⟩ c
        (reSource (reSource (c ⋙ underArrow _) (toLast y.base z.1 c))
          (toSources y.base z.1 _ hc)) rfl rfl
        (fun l => ?_) rfl).symm
      show (y.base.map (homOfLE _) ≫ eqToHom _) ≫ y.base.map (homOfLE _) ≫ (c.obj l).hom =
        𝟙 _ ≫ y.base.map (homOfLE _) ≫ (c.obj l).hom ≫ 𝟙 _
      exact step_through y.base _ _ _ _
    · refine (hFT Δ _ trivial hz).trans ?_
      refine congrArg (fun a => (y.fibre (Fin.last k)).1.app Δ (z.1.1, a)) ?_
      refine Eq.trans ?_ (underChain_underArrow c rfl)
      refine underChain_congr _ _ rfl fun l => ?_
      show y.base.map (homOfLE _) ≫ (c.obj l).hom = eqToHom _ ≫ (c.obj l).hom ≫ 𝟙 _
      exact (congrArg (· ≫ (c.obj l).hom) (map_homOfLE_eq y.base (Fin.le_last _)
        (prismMonotone_eq_last (z := z.1) hz l))).trans
          (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)

omit hb in
/-- A simplex with a slice section extending the given ones, with a family of homotopies from its
last component to that of the simplex of the relative nerve, constant over the boundary. -/
theorem exists_prismSection (hp : IsCoCartesianFibration p) {k : ℕ}
    (b : (∂Δ[k + 1] : SSet.{u}) ⟶ elements p) (y : Simplex (straighten p) (k + 1))
    (hb : b ≫ elementsToRelativeNerve p = (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌))) :
    ∃ (s : (arrOver (SSet.yonedaEquiv.symm y.base : (Δ[k + 1] : SSet.{u}) ⟶ nerve I) :
        SSet.{u}) ⟶ C)
      (hs : IsSliceSection p (SSet.yonedaEquiv.symm y.base) s)
      (V : (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ straightenObj p (y.base.obj (Fin.last (k + 1)))),
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm
          ((⟨y.base, s, hs⟩ : SectionSimplex p (k + 1)) : (elements p).obj (op ⦋k + 1⦌)) = b ∧
      (prismPart (k + 1)).ι ≫ V =
        (prismPart (k + 1)).ι ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (y.fibre (Fin.last (k + 1))) ∧
      ι₀ ≫ V = SSet.yonedaEquiv.symm
        ((⟨y.base, s, hs⟩ : SectionSimplex p (k + 1)).fibre (Fin.last (k + 1))) := by
  obtain ⟨s', hs', hglue, htop⟩ := exists_prismPartSection b y hb
  let L := prismPart.{u} (k + 1)
  let a := prismBase.{u} y.base
  let B : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  let j : (B : SSet.{u}) ⊗ Δ[1] ⟶ (L : SSet.{u}) :=
    { app := fun _ => ↾fun z => ⟨(z.1.1, z.2), Or.inl z.1.2⟩
      naturality := fun _ _ _ => rfl }
  let jt : (Δ[k + 1] : SSet.{u}) ⟶ (L : SSet.{u}) :=
    Subcomplex.lift (ι₁ : (Δ[k + 1] : SSet.{u}) ⟶ _) (by
      rintro Δ _ ⟨x, rfl⟩
      exact Or.inr fun _ => rfl)
  let Q : (L : SSet.{u}) ⟶ C := diag (L.ι ≫ a) ≫ s'
  have hQ : Q ≫ p = L.ι ≫ a := by rw [Category.assoc, hs'.1, diag_tgtMap]
  have : SSet.InnerFibration p := hp.1
  have : SSet.Quasicategory C := SSet.quasicategory_of_innerFibration p
  have hK : ι₁ ≫ j ≫ Q = B.ι ≫ jt ≫ Q := by
    rw [← Category.assoc, ← Category.assoc]
    rfl
  obtain ⟨T, hT₁, hTB⟩ := exists_extension_prism (j ≫ Q) (jt ≫ Q) hK (fun v hv => by
    let g := glueSection b (boundary_base b y hb)
    let a₀ := B.ι ≫
      (SSet.yonedaEquiv.symm y.base : (Δ[k + 1] : SSet.{u}) ⟶ nerve I)
    suffices e : (j ≫ Q).app (op ⦋1⦌) ((B : SSet.{u}).σ 0 v, stdSimplex.objMk₁ 1) =
        C.σ 0 ((diag a₀ ≫ g).app _ v) by
      rw [e]
      exact SSet.isEquivalenceEdge_σ _
    refine Eq.trans ?_ (σ_naturality_apply (diag a₀ ≫ g) 0 v)
    refine (hglue _ ((B : SSet.{u}).σ 0 v) (stdSimplex.objMk₁ 1)
      ((nerveMap (idArrow I)).app (op ⦋1⦌)
        (a.app (op ⦋1⦌) (((B : SSet.{u}).σ 0 v).1, stdSimplex.objMk₁ 1)))
      (Or.inl ((B : SSet.{u}).σ 0 v).2) rfl rfl).trans ?_
    refine congrArg (g.app _) (Subtype.ext (Prod.ext rfl ?_))
    have hφ : ∀ l, prismMonotone ((((B : SSet.{u}).σ 0 v).1, stdSimplex.objMk₁ 1) :
        ((Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌)) l =
          stdSimplex.asOrderHom ((B : SSet.{u}).σ 0 v).1 l := fun l => by
      show prismVertex _ _ = _
      rw [show stdSimplex.asOrderHom ((B : SSet.{u}).σ 0 v).1 l = Fin.last (k + 1) from
        (congrArg (stdSimplex.asOrderHom v.1) (show ((SimplexCategory.σ (0 : Fin 1)).toOrderHom l) =
          (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _)).trans hv]
      unfold prismVertex
      split <;> rfl
    refine chain_ext rfl (congrArg (fun m : Fin 2 →o Fin (k + 2) =>
      y.base.whiskerLeft m.monotone.functor) (OrderHom.ext _ _ (funext hφ))) fun l => ?_
    show (y.base.map (homOfLE _) ≫ eqToHom _) ≫ 𝟙 _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    exact step_id y.base _ (hφ l).symm _ _ _)
  have htB : ∀ Δ (z : (L : SSet.{u}).obj Δ), T.app Δ z.1 = Q.app Δ z := fun Δ z => by
    rcases z.2 with hz | hz
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hTB Δ)
        ((⟨z.1.1, hz⟩, z.1.2) : ((B : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans rfl
    · have e : z = jt.app Δ z.1.1 :=
        Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun l => hz l))
      rw [e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hT₁ Δ) z.1.1
  have ht : T ≫ p = a := by
    refine prism_hom_ext (k := k) ?_ ?_
      (c := (Functor.const (Fin 1)).obj (y.base.obj (Fin.last (k + 1)))) ?_
    · rw [← Category.assoc, hTB, Category.assoc, hQ]
      rfl
    · rw [← Category.assoc, hT₁, Category.assoc, hQ]
      rfl
    · refine (whiskerLeft_eq_const y.base _ fun l => ?_).symm
      show prismVertex _ (Fin.last (k + 1)) = _
      unfold prismVertex
      split <;> rfl
  have hc : L.ι ≫ T = diag (L.ι ≫ a) ≫ s' :=
    NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => htB Δ z)
  obtain ⟨S, hS, hSL, -⟩ := exists_sliceSection hp L s' hs' T ht hc
  have hSL' : ∀ Δ (z : ((Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj Δ) (hz : z ∈ L.obj Δ) (c) (h) (h'),
      S.app Δ ⟨(z, c), h⟩ = s'.app Δ ⟨(⟨z, hz⟩, c), h'⟩ := fun Δ z hz c h h' =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hSL Δ) ⟨(⟨z, hz⟩, c), h'⟩
  have hu : IsUnderSection p (y.base.obj (Fin.last (k + 1))) (prismPush y.base ≫ S) := by
    refine ⟨?_, fun v e => hS.2 _ ⟨v, rfl⟩⟩
    rw [Category.assoc, hS.1]
    rfl
  refine ⟨arrMap ι₀ (ι₀_prismBase y.base) ≫ S, hS.arrMap _, curryValue _ hu, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine SectionSimplex.ext' (glue_app (boundary_base b y hb) x).symm fun Δ' z hz hz' => ?_
    obtain ⟨β, c⟩ := z
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective β
    have hm : (b.app Δ x).base = y.base.whiskerLeft
        (stdSimplex.asOrderHom x.1).monotone.functor :=
      glue_app (boundary_base b y hb) x
    let x' : (B : SSet.{u}).obj Δ' := (B : SSet.{u}).map f.op x
    let e₀ : (Δ[1] : SSet.{u}).obj Δ' := stdSimplex.const 1 0 Δ'
    have hc' : y.base.whiskerLeft (prismMonotone ((x'.1, e₀) :
        ((Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj Δ')).monotone.functor = c ⋙ Arrow.leftFunc := by
      refine Eq.trans ?_ ((congrArg (fun a : ComposableArrows I Δ.unop.len =>
        (nerve I).map f.op a) hm).symm.trans (Eq.trans rfl hz'))
      rfl
    have hr : reSource c (toSources y.base (x'.1, e₀) c hc') = c := by
      refine chain_ext hc' rfl fun l => ?_
      exact step_self y.base _ _ _ _ _
    refine (hSL' Δ' ((x'.1, e₀)) (Or.inl x'.2) c hc' hc').trans ?_
    refine (hglue Δ' x' e₀ c (Or.inl x'.2) hc' hc').trans ?_
    have hg : ((x', c) : ((B : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ') ∈
        (arrOver (B.ι ≫ SSet.yonedaEquiv.symm y.base)).obj Δ' := hc'
    have e : ((x', reSource c (toSources y.base (x'.1, e₀) c hc')) :
        ((B : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ') = (x', c) := Prod.ext rfl hr
    refine (congrArg ((glueSection b (boundary_base b y hb)).app Δ')
      (Subtype.ext e : _ = (⟨(x', c), hg⟩ : (arrOver (B.ι ≫
        (SSet.yonedaEquiv.symm y.base : (Δ[k + 1] : SSet.{u}) ⟶ nerve I)) :
          SSet.{u}).obj Δ'))).trans ?_
    have hb' : ((elements p).map f.op (b.app Δ x)).base = (srcNerve I).app Δ' c := hz'
    exact (sect_congr (NatTrans.naturality_apply b f.op x) _ _ (generic_mem _ hb')).trans
      (sect_app_eq (b.app Δ x) f.op c hz' (generic_mem _ hb')).symm
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
    refine NatTrans.ext (funext fun Δ' => ConcreteCategory.hom_ext _ _ fun w => ?_)
    let z' : (L : SSet.{u}).obj Δ' := (L : SSet.{u}).map (stdSimplex.objEquiv w.1).op z
    exact (hSL' Δ' z'.1 z'.2 (reSource (w.2 ⋙ underArrow _) (toLast y.base z'.1 w.2)) rfl rfl).trans
      (htop Δ' z' w.2 rfl)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
    refine NatTrans.ext (funext fun Δ' => ConcreteCategory.hom_ext _ _ fun w => ?_)
    rfl

end

end InfinityCat.Rectification
