/-
Prescriptions at the edges of a sub-simplicial set.
-/
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge

/-!
# Prescriptions along a map injective on edges

A replacement of the edges of restricted data is a consistent set of prescriptions at the images
of the edges, and every larger consistent set gives back, on the source, the replaced data.

* `CellMap.along`: the prescriptions; `CellMap.isConsistent_along`.
* `CellMap.comp_toHom_gauged`: the restriction of the gauged data.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K L : SSet.{w + 2}}

theorem sigma_edge_ext {a b a' b' : K _⦋0⦌} {e : SSet.Edge a b} {e' : SSet.Edge a' b'}
    (h : e.edge = e'.edge) :
    (⟨a, b, e⟩ : Σ a b : K _⦋0⦌, SSet.Edge a b) = ⟨a', b', e'⟩ := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (K.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (K.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

theorem replace_congr (D : CellMap k K)
    {g g' : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (D.obj a ⟶ D.obj b)}
    {η : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g e ⟶ D.map e}
    {η' : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g' e ⟶ D.map e}
    (h₁ : ∀ a : K _⦋0⦌, g (SSet.Edge.id a) = 𝟙 (D.obj a))
    (h₂ : ∀ a : K _⦋0⦌, η (SSet.Edge.id a) = eqToHom ((h₁ a).trans (D.map_id a).symm))
    (h₁' : ∀ a : K _⦋0⦌, g' (SSet.Edge.id a) = 𝟙 (D.obj a))
    (h₂' : ∀ a : K _⦋0⦌, η' (SSet.Edge.id a) = eqToHom ((h₁' a).trans (D.map_id a).symm))
    (h : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (⟨g e, η e⟩ : D.Replacement e) = ⟨g' e, η' e⟩) :
    D.replace g η h₁ h₂ = D.replace g' η' h₁' h₂' := by
  obtain rfl : @g = @g' := funext fun _ => funext fun _ => funext fun e =>
    congrArg (fun r : D.Replacement e => r.1) (h e)
  have h' : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), η e = η' e := fun {a b} e => by
    have key : ∀ {r r' : D.Replacement e}, r = r' → HEq r.2 r'.2 := by
      rintro r _ rfl
      rfl
    exact eq_of_heq (key (h e))
  obtain rfl : @η = @η' := funext fun _ => funext fun _ => funext fun e => h' e
  rfl

variable (D : CellMap k L) (f : K ⟶ L)
  (g : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → ((D.comap f).obj a ⟶ (D.comap f).obj b))
  (η : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g e ⟶ (D.comap f).map e)

/-- The prescriptions at the images of the edges. -/
def along : Set D.Prescription :=
  Set.range fun p : Σ a b : K _⦋0⦌, SSet.Edge a b =>
    ⟨f.app _ p.1, f.app _ p.2.1, p.2.2.map f, ⟨g p.2.2, η p.2.2⟩⟩

variable {D f g η} (hf : Function.Injective (f.app (op ⦋1⦌)))
  (g_id : ∀ a : K _⦋0⦌, g (SSet.Edge.id a) = 𝟙 ((D.comap f).obj a))
  (η_id : ∀ a : K _⦋0⦌,
    η (SSet.Edge.id a) = eqToHom ((g_id a).trans ((D.comap f).map_id a).symm))

include hf g_id η_id in
/-- The prescriptions are consistent. -/
theorem isConsistent_along : D.IsConsistent (D.along f g η) where
  eq_of_edge := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ he
    obtain rfl : p = q := sigma_edge_ext (hf he)
    rfl
  isTrivial_id a r hr := by
    obtain ⟨⟨x, y, e⟩, he⟩ := hr
    have ha : f.app _ x = a := congrArg Sigma.fst he
    subst ha
    have h₁ : f.app _ e.edge = (SSet.Edge.id (f.app _ x)).edge :=
      congrArg (fun p : D.Prescription => p.2.2.1.edge) he
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 (sigma_edge_ext (K := K) (e := e)
      (e' := SSet.Edge.id x) (hf (h₁.trans (SSet.σ_naturality_apply f 0 x).symm)))
    obtain ⟨e₁, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₂)
    subst y
    obtain rfl := eq_of_heq h₃
    have key : ∀ {e' : SSet.Edge (f.app _ x) (f.app _ x)} (r' : D.Replacement e'),
        (⟨f.app _ x, f.app _ x, e', r'⟩ : D.Prescription) =
          ⟨f.app _ x, f.app _ x, SSet.Edge.id (f.app _ x), r⟩ → r'.IsTrivial → r.IsTrivial := by
      intro e' r' h hr'
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      exact eq_of_heq h ▸ hr'
    exact key _ he ⟨(g_id x).trans ((D.comap f).map_id x).symm, η_id x⟩

/-- Every larger consistent set gives the replaced data on the source. -/
theorem comp_toHom_gauged {Std : Set D.Prescription} (hStd : D.IsConsistent Std)
    (hsub : D.along f g η ⊆ Std) :
    f ≫ (D.gauged hStd).toHom = ((D.comap f).replace g η g_id η_id).toHom := by
  refine ((D.gauged hStd).toHom_comap f).symm.trans (congrArg CellMap.toHom ?_)
  refine Eq.trans (b := (D.comap f).replace (fun e => (D.prescribed Std (e.map f)).1)
    (fun e => (D.prescribed Std (e.map f)).2)
    (fun a => ?_) (fun a => ?_)) rfl (replace_congr _ _ _ _ _ fun e => ?_)
  · exact (congrArg (fun t : SSet.Edge (f.app _ a) (f.app _ a) => (D.prescribed Std t).1)
      (SSet.Edge.map_id a f)).trans
        ((isTrivial_prescribed_id hStd (f.app _ a)).choose.trans (D.map_id _)) |>.trans rfl
  · have key : ∀ {e : SSet.Edge (f.app _ a) (f.app _ a)} (_ : e = SSet.Edge.id _)
        (h : (D.prescribed Std e).1 = D.map e),
        (D.prescribed Std e).2 = eqToHom h := by
      rintro e rfl h
      exact (isTrivial_prescribed_id hStd (f.app _ a)).choose_spec
    exact key (SSet.Edge.map_id a f) _
  · exact prescribed_eq hStd (hsub ⟨⟨_, _, e⟩, rfl⟩)

end FactorizationHomology.Bridge.CellMap

end
