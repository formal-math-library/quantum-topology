import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Companion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictPaths

/-!
# A unit composite from a composite up to paths

Let `P` be a class of invertible arrows of a calculus of squares along which the ends of an edge
can be moved.  If `B ⊗ c` and `e ⊗ B` have, up to `P`, a composite isomorphic to the identity of
`B` by an element of `P`, the middle vertices differing by a product of loops of the three
factors, then after moving the second end of `c` by a product of loops the two edges have the
identity as a composite up to an element of `P` with identity sides.  No coherence of the loops
is assumed: they are cancelled along degenerate arrows.

## Main definitions and results

* `HigherCat.PointedMorita.PathClass`: such a class.
* `HigherCat.PointedMorita.WeakCalculus.pathClass`: the paths of families.
* `HigherCat.PointedMorita.PathClass.exists_hasUnitPath`: the theorem.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- A class of invertible arrows closed under the operations of a calculus of squares, along which
the ends of an edge can be moved. -/
structure PathClass (C : SquareCalculus.{u}) : Type u where
  /-- The arrows of the class. -/
  IsPath {n : ℕ} : C.Mor n → Prop
  isPath_one {n : ℕ} (x : C.Ob n) : IsPath (C.one x)
  isPath_comp {n : ℕ} {f g : C.Mor n} (h : C.tgt f = C.src g) :
    IsPath f → IsPath g → IsPath (C.comp f g h)
  exists_symm {n : ℕ} {f : C.Mor n} : IsPath f →
    ∃ (g : C.Mor n) (h : C.tgt f = C.src g) (h' : C.tgt g = C.src f),
      IsPath g ∧ C.comp f g h = C.one (C.src f) ∧ C.comp g f h' = C.one (C.tgt f)
  isPath_resM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {f : C.Mor n} : IsPath f → IsPath (C.resM θ f)
  isPath_tenM {n : ℕ} {f g : C.Mor n} : IsPath f → IsPath g → IsPath (C.tenM f g)
  exists_reframe (x : C.Ob 1) (p₀ p₁ : C.Mor 0) : IsPath p₀ → IsPath p₁ →
    C.src p₀ = C.res (vtx ![0]) x → C.src p₁ = C.res (vtx ![1]) x →
    ∃ k, IsPath k ∧ C.src k = x ∧ C.resM (vtx ![0]) k = p₀ ∧ C.resM (vtx ![1]) k = p₁
  exists_move {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} :
    IsCover θ φ γ δ → ∀ (x : C.Ob n) (f : C.Mor a) (g : C.Mor b), IsPath f → IsPath g →
      C.src f = C.res θ x → C.src g = C.res φ x → C.resM γ f = C.resM δ g →
      ∃ w, IsPath w ∧ C.src w = x ∧ C.resM θ w = f ∧ C.resM φ w = g

/-- The paths of the families of a weak calculus of squares. -/
def WeakCalculus.pathClass (E : WeakCalculus.{u}) : PathClass E.squareCalculus where
  IsPath f := WeakCalculus.FamilyHom.IsPath f
  isPath_one x := WeakCalculus.FamilyHom.isPath_id x
  isPath_comp h hf hg := hf.comp hg h
  exists_symm hf := hf.exists_symm
  isPath_resM θ _ hf := hf.restrict θ
  isPath_tenM hf hg := hf.tensor hg
  exists_reframe x p₀ p₁ hp₀ hp₁ h₀ h₁ :=
    WeakCalculus.FamilyHom.exists_reframe x p₀ p₁ hp₀ hp₁ h₀ h₁
  exists_move hC x f g hf hg hs ht e :=
    WeakCalculus.FamilyHom.exists_move_of_cover hC x f g hf hg hs ht e

namespace PathClass

open SquareData

variable {C : SquareCalculus.{u}} (P : PathClass C) {m n : ℕ}

/-- A member of the class is invertible. -/
theorem isIso {f : C.Mor n} (hf : P.IsPath f) : C.IsIso f := by
  obtain ⟨g, h, h', -, e, e'⟩ := P.exists_symm hf
  exact ⟨g, h, h', e, e'⟩

/-- A degenerate arrow on a member of the class is one. -/
theorem isPath_degM {f : C.Mor 0} (hf : P.IsPath f) : P.IsPath (C.degM n f) :=
  P.isPath_resM _ hf

/-- Some composite of the edges `h₁` and `h₂` is joined to the identity of `x` by an element of
the class with identity sides. -/
def HasUnitPath (x : C.Ob 0) (h₁ h₂ : C.Ob 1) : Prop :=
  ∃ (K : C.Ob 2) (κ : C.Mor 1), C.res (vtx ![0, 1]) K = h₁ ∧ C.res (vtx ![1, 2]) K = h₂ ∧
    C.src κ = C.res (vtx ![0, 2]) K ∧ C.tgt κ = C.deg 1 x ∧ P.IsPath κ ∧
    C.resM (vtx ![0]) κ = C.one x ∧ C.resM (vtx ![1]) κ = C.one x

variable {P} in
/-- A unit composite up to the class is a unit composite. -/
theorem HasUnitPath.hasUnitComposite {x : C.Ob 0} {h₁ h₂ : C.Ob 1} (h : P.HasUnitPath x h₁ h₂) :
    C.HasUnitComposite x h₁ h₂ := by
  obtain ⟨K, κ, k₁, k₂, hs, ht, hκ, h₀, h₁'⟩ := h
  exact ⟨K, κ, k₁, k₂, hs, ht, P.isIso hκ, h₀, h₁'⟩

/-- From a composite up to the class to an exact unit composite. -/
theorem exists_hasUnitPath {B σB : C.Ob 0} {e c : C.Ob 1} (c₀ : C.res (vtx ![0]) c = C.unit 0)
    (c₁ : C.res (vtx ![1]) c = C.ten σB B) (e₀ : C.res (vtx ![0]) e = C.ten B σB)
    (e₁ : C.res (vtx ![1]) e = C.unit 0) {K : C.Ob 2} {k₁ k₂ q : C.Mor 1}
    (hk₁ : P.IsPath k₁) (hk₂ : P.IsPath k₂) (hq : P.IsPath q)
    (k₁s : C.src k₁ = C.res (vtx ![0, 1]) K) (k₁t : C.tgt k₁ = C.ten (C.deg 1 B) c)
    (k₂s : C.src k₂ = C.res (vtx ![1, 2]) K) (k₂t : C.tgt k₂ = C.ten e (C.deg 1 B))
    (qs : C.src q = C.res (vtx ![0, 2]) K) (qt : C.tgt q = C.deg 1 B)
    {d₁ d₂ d₃ : C.Mor 0} (hd₁ : P.IsPath d₁) (hd₂ : P.IsPath d₂) (hd₃ : P.IsPath d₃)
    (d₁s : C.src d₁ = B) (d₂s : C.src d₂ = σB) (d₃s : C.src d₃ = B)
    (d₁t : C.tgt d₁ = B) (d₂t : C.tgt d₂ = σB) (d₃t : C.tgt d₃ = B)
    (hm : ∀ h, C.resM (vtx ![1]) k₁ =
      C.comp (C.resM (vtx ![0]) k₂) (C.tenM d₁ (C.tenM d₂ d₃)) h) :
    ∃ (r : C.Mor 1) (u v : C.Mor 0), P.IsPath r ∧ P.IsPath u ∧ P.IsPath v ∧ C.src r = c ∧
      C.src u = σB ∧ C.tgt u = σB ∧ C.src v = B ∧ C.tgt v = B ∧
      C.resM (vtx ![0]) r = C.one (C.unit 0) ∧ C.resM (vtx ![1]) r = C.tenM u v ∧
      P.HasUnitPath B (C.ten (C.deg 1 B) (C.tgt r)) (C.ten e (C.deg 1 B)) := by
  obtain ⟨a₁, a₁s, a₁t, ha₁, ea₁, ea₁'⟩ := P.exists_symm hd₁
  obtain ⟨a₂, a₂s, a₂t, ha₂, ea₂, -⟩ := P.exists_symm hd₂
  obtain ⟨a₃, a₃s, a₃t, ha₃, ea₃, -⟩ := P.exists_symm hd₃
  rw [d₁t] at a₁s; rw [d₂t] at a₂s; rw [d₃t] at a₃s
  rw [d₁s] at a₁t ea₁; rw [d₂s] at a₂t ea₂; rw [d₃s] at a₃t ea₃
  have res₀ : ∀ {x : C.Ob 2}, C.res (vtx ![0]) (C.res (vtx ![0, 2]) x) =
      C.res (vtx ![0]) (C.res (vtx ![0, 1]) x) := fun {x} => by
    rw [C.res_res, C.res_res]
    exact congrArg (C.res · x) (by decide)
  have res₁ : ∀ {x : C.Ob 2}, C.res (vtx ![1]) (C.res (vtx ![0, 2]) x) =
      C.res (vtx ![1]) (C.res (vtx ![1, 2]) x) := fun {x} => by
    rw [C.res_res, C.res_res]
    exact congrArg (C.res · x) (by decide)
  -- the loop moving the target of `q` and the loop of the last factor
  have t₀ : C.tgt (C.resM (vtx ![0]) q) = B := by rw [C.tgt_resM, qt, C.res_deg, C.deg_zero]
  have t₁ : C.tgt (C.resM (vtx ![1]) q) = B := by rw [C.tgt_resM, qt, C.res_deg, C.deg_zero]
  have k₀ : C.tgt (C.resM (vtx ![0]) k₁) = B := by
    rw [C.tgt_resM, k₁t, C.res_ten, C.res_deg, C.deg_zero, c₀, C.ten_unit]
  have k₃ : C.tgt (C.resM (vtx ![1]) k₂) = B := by
    rw [C.tgt_resM, k₂t, C.res_ten, C.res_deg, C.deg_zero, e₁, C.unit_ten]
  obtain ⟨q', q's, q't, hq', eq', -⟩ := P.exists_symm (P.isPath_resM (vtx ![0]) hq)
  rw [t₀] at q's
  have q't' : C.tgt q' = C.src (C.resM (vtx ![0]) k₁) := by
    rw [q't, C.src_resM, C.src_resM, qs, k₁s, res₀]
  have hη' : C.tgt (C.resM (vtx ![0]) k₁) = C.src a₁ := k₀.trans a₁s
  have hη : C.tgt q' = C.src (C.comp _ a₁ hη') := q't'.trans (C.src_comp _ _ _).symm
  obtain ⟨η, hηP, eη⟩ : ∃ η, P.IsPath η ∧ η = C.comp q' _ hη :=
    ⟨_, P.isPath_comp _ hq' (P.isPath_comp _ (P.isPath_resM _ hk₁) ha₁), rfl⟩
  have ηs : C.src η = B := by rw [eη, C.src_comp, ← q's]
  have ηt : C.tgt η = B := by rw [eη, C.tgt_comp, C.tgt_comp, a₁t]
  obtain ⟨k', k's, k't, hk', ek', -⟩ := P.exists_symm (P.isPath_resM (vtx ![1]) hk₂)
  rw [k₃] at k's
  have k't' : C.tgt k' = C.src (C.resM (vtx ![1]) q) := by
    rw [k't, C.src_resM, C.src_resM, qs, k₂s, res₁]
  have hl' : C.tgt (C.resM (vtx ![1]) q) = C.src η := t₁.trans ηs.symm
  have hl : C.tgt k' = C.src (C.comp _ η hl') := k't'.trans (C.src_comp _ _ _).symm
  obtain ⟨l, hlP, el⟩ : ∃ l, P.IsPath l ∧ l = C.comp k' _ hl :=
    ⟨_, P.isPath_comp _ hk' (P.isPath_comp _ (P.isPath_resM _ hq) hηP), rfl⟩
  have ls : C.src l = B := by rw [el, C.src_comp, ← k's]
  have lt : C.tgt l = B := by rw [el, C.tgt_comp, C.tgt_comp, ηt]
  -- moving the second end of `c`
  have ha₃l : C.tgt a₃ = C.src l := a₃t.trans ls.symm
  have hv : C.src (C.comp a₃ l ha₃l) = B ∧ C.tgt (C.comp a₃ l ha₃l) = B :=
    ⟨by rw [C.src_comp, ← a₃s], by rw [C.tgt_comp, lt]⟩
  obtain ⟨r, hr, rs, r₀, r₁⟩ := P.exists_reframe c (C.one (C.unit 0))
    (C.tenM a₂ (C.comp a₃ l ha₃l)) (P.isPath_one _)
    (P.isPath_tenM ha₂ (P.isPath_comp _ ha₃ hlP))
    (by rw [C.src_one, c₀]) (by rw [C.src_tenM, ← a₂s, hv.1, c₁])
  refine ⟨r, a₂, C.comp a₃ l ha₃l, hr, ha₂, P.isPath_comp _ ha₃ hlP, rs, a₂s.symm, a₂t, hv.1,
    hv.2, r₀, r₁, ?_⟩
  -- the two edges, moved
  have h₁ : C.tgt k₁ = C.src (C.tenM (C.degM 1 a₁) r) := by
    rw [k₁t, C.src_tenM, C.src_degM, ← a₁s, rs]
  have h₂ : C.tgt k₂ = C.src (C.tenM (C.one e) (C.degM 1 l)) := by
    rw [k₂t, C.src_tenM, C.src_one, C.src_degM, ls]
  obtain ⟨w, hwP, ws, w₁, w₂⟩ := P.exists_move isCover_two K (C.comp k₁ _ h₁) (C.comp k₂ _ h₂)
    (P.isPath_comp _ hk₁ (P.isPath_tenM (P.isPath_degM ha₁) hr))
    (P.isPath_comp _ hk₂ (P.isPath_tenM (P.isPath_one _) (P.isPath_degM hlP)))
    (by rw [C.src_comp, k₁s]) (by rw [C.src_comp, k₂s]) (by
      obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![1]) h₁ rfl
        (by rw [C.resM_tenM, C.resM_degM, C.degM_zero, r₁] :
          C.resM (vtx ![1]) (C.tenM (C.degM 1 a₁) r) =
            C.tenM a₁ (C.tenM a₂ (C.comp a₃ l ha₃l)))
      obtain ⟨g', eg'⟩ := resM_comp_eq (vtx ![0]) h₂ rfl
        (by rw [C.resM_tenM, C.resM_one, C.resM_degM, C.degM_zero, e₀] :
          C.resM (vtx ![0]) (C.tenM (C.one e) (C.degM 1 l)) =
            C.tenM (C.one (C.ten B σB)) l)
      have hm' : C.tgt (C.resM (vtx ![0]) k₂) = C.src (C.tenM d₁ (C.tenM d₂ d₃)) := by
        rw [C.src_tenM, C.src_tenM, d₁s, d₂s, d₃s, C.tgt_resM, k₂t, C.res_ten, e₀, C.res_deg,
          C.deg_zero, C.ten_assoc]
      rw [eg, eg', C.comp_congr (hm hm') rfl, C.assoc _ _ _ hm' (by
        rw [C.tgt_tenM, C.tgt_tenM, d₁t, d₂t, d₃t, C.src_tenM, C.src_tenM, ← a₁s, ← a₂s, hv.1])]
      refine C.comp_congr rfl ?_ _
      refine (C.tenM_comp _ _ _ _ (d₁t.trans a₁s) (by
        rw [C.tgt_tenM, d₂t, d₃t, C.src_tenM, ← a₂s, hv.1])).symm.trans ?_
      rw [ea₁, ← C.tenM_one, C.tenM_assoc]
      refine congrArg (C.tenM _) ((C.tenM_comp _ _ _ _ (d₂t.trans a₂s)
        (d₃t.trans hv.1.symm)).symm.trans (congrArg₂ C.tenM ea₂ ?_))
      rw [← C.assoc d₃ a₃ l (d₃t.trans a₃s) ha₃l, C.comp_congr ea₃ rfl, C.one_comp'])
  have N₁ : C.res (vtx ![0, 1]) (C.tgt w) = C.ten (C.deg 1 B) (C.tgt r) := by
    rw [← C.tgt_resM, w₁, C.tgt_comp, C.tgt_tenM, C.tgt_degM, a₁t]
  have N₂ : C.res (vtx ![1, 2]) (C.tgt w) = C.ten e (C.deg 1 B) := by
    rw [← C.tgt_resM, w₂, C.tgt_comp, C.tgt_tenM, C.tgt_one, C.tgt_degM, lt]
  obtain ⟨w', ww, ww', hw', ew, ew'⟩ := P.exists_symm (P.isPath_resM (vtx ![0, 2]) hwP)
  have hqη : C.tgt q = C.src (C.degM 1 η) := by rw [qt, C.src_degM, ηs]
  have hκ : C.tgt w' = C.src (C.comp q _ hqη) := by
    rw [ww', C.src_resM, ws, C.src_comp, qs]
  refine ⟨C.tgt w, C.comp w' _ hκ, N₁, N₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.src_comp, ← ww, C.tgt_resM]
  · rw [C.tgt_comp, C.tgt_comp, C.tgt_degM, ηt]
  · exact P.isPath_comp _ hw' (P.isPath_comp _ hq (P.isPath_degM hηP))
  all_goals
    obtain ⟨g, eg⟩ : ∃ h, C.resM _ (C.comp w' _ hκ) =
      C.comp (C.resM _ w') (C.resM _ (C.comp q _ hqη)) h := ⟨_, C.resM_comp _ _ _ hκ⟩
  · have e : C.resM (vtx ![0]) (C.comp q _ hqη) =
        C.resM (vtx ![0]) (C.resM (vtx ![0, 2]) w) := by
      obtain ⟨g₁, eg₁⟩ := resM_comp_eq (vtx ![0]) hqη rfl
        ((C.resM_degM _ η).trans (C.degM_zero η))
      obtain ⟨g₂, eg₂⟩ := resM_comp_eq (vtx ![0]) h₁ rfl
        (by rw [C.resM_tenM, C.resM_degM, C.degM_zero, r₀, C.tenM_unit] :
          C.resM (vtx ![0]) (C.tenM (C.degM 1 a₁) r) = a₁)
      have w₀ : C.resM (vtx ![0]) (C.resM (vtx ![0, 2]) w) =
          C.resM (vtx ![0]) (C.comp k₁ _ h₁) := by
        rw [← w₁, C.resM_resM, C.resM_resM]
        exact congrArg (C.resM · w) (by decide)
      rw [eg₁, w₀, eg₂]
      refine (C.comp_congr rfl eη _).trans ?_
      rw [← C.assoc _ _ _ (t₀.trans q's) hη, C.comp_congr eq' rfl]
      exact C.one_comp' _
    rw [eg, C.comp_congr rfl e, ← C.resM_comp _ _ _ ww', ew', C.resM_one, C.tgt_resM, res₀, N₁,
      C.res_ten, C.res_deg, C.deg_zero, ← C.tgt_resM, r₀, C.tgt_one, C.ten_unit]
  · have e : C.resM (vtx ![1]) (C.comp q _ hqη) =
        C.resM (vtx ![1]) (C.resM (vtx ![0, 2]) w) := by
      obtain ⟨g₁, eg₁⟩ := resM_comp_eq (vtx ![1]) hqη rfl
        ((C.resM_degM _ η).trans (C.degM_zero η))
      obtain ⟨g₂, eg₂⟩ := resM_comp_eq (vtx ![1]) h₂ rfl
        (by rw [C.resM_tenM, C.resM_one, C.resM_degM, C.degM_zero, e₁, C.unit_tenM] :
          C.resM (vtx ![1]) (C.tenM (C.one e) (C.degM 1 l)) = l)
      have w₀ : C.resM (vtx ![1]) (C.resM (vtx ![0, 2]) w) =
          C.resM (vtx ![1]) (C.comp k₂ _ h₂) := by
        rw [← w₂, C.resM_resM, C.resM_resM]
        exact congrArg (C.resM · w) (by decide)
      rw [eg₁, w₀, eg₂]
      refine Eq.trans ?_ (C.comp_congr rfl el.symm
        ((k₃.trans k's).trans (C.src_comp k' _ hl).symm))
      rw [← C.assoc _ _ _ (k₃.trans k's) hl, C.comp_congr ek' rfl]
      exact (C.one_comp' _).symm
    rw [eg, C.comp_congr rfl e, ← C.resM_comp _ _ _ ww', ew', C.resM_one, C.tgt_resM, res₁, N₂,
      C.res_ten, C.res_deg, C.deg_zero, e₁, C.unit_ten]

end PathClass

end HigherCat.PointedMorita
