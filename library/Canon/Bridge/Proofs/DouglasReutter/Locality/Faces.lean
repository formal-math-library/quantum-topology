/-
The states that the labels of the triangles of a tetrahedron and of a 4-simplex name.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Transport

/-!
# States named by the labels of faces

A labelling names a state on a tetrahedron when the labels of the four triangles are those of
the state, and then the weight of the tetrahedron with that state is one.  Triangle labels with
common objects on their edges name a state, and states on the five tetrahedra of a 4-simplex
named by one labelling are the faces of a state on it.

* `DouglasReutter.Locality.HasEdges`, `DouglasReutter.Locality.HasFaces`: labels naming states.
* `DouglasReutter.Locality.weight_tetrahedron`: the weight of a tetrahedron.
* `DouglasReutter.Locality.exists_pentLabel`: the state on a 4-simplex.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] {V : Type*} [LinearOrder V]

/-- The label `l` of the triangle `t` is a 1-morphism between the objects `o` of its edges. -/
def HasEdges (o : Finset V → B) (t : Finset V) (l : Label ω k) : Prop :=
  ∃ x y z, x < y ∧ y < z ∧ t = {x, y, z} ∧
    ∃ g : ω.hom (o {x, y}) (o {y, z}) (o {x, z}), l = .ofTri g

/-- The labels that `f` gives the triangles of `s` are those of the state `τ`. -/
def HasFaces (f : Finset V → Label ω k) (s : Finset V) (τ : TetLabel ω) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} ∧ f {b, c, d} = .ofTri τ.t₁₂₃ ∧
    f {a, c, d} = .ofTri τ.t₀₂₃ ∧ f {a, b, d} = .ofTri τ.t₀₁₃ ∧ f {a, b, c} = .ofTri τ.t₀₁₂

/-- A triangle has one increasing listing. -/
theorem eq_of_triple_eq {x y z x' y' z' : V} (hxy : x < y) (hyz : y < z) (hxy' : x' < y')
    (hyz' : y' < z') (e : ({x, y, z} : Finset V) = {x', y', z'}) :
    x = x' ∧ y = y' ∧ z = z' := by
  have h3 : ({x, y, z} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
  obtain ⟨e₀, e₁, e₂⟩ := orderEmbOfFin_three hxy hyz rfl h3
  obtain ⟨e₀', e₁', e₂'⟩ := orderEmbOfFin_three hxy' hyz' e h3
  exact ⟨e₀.symm.trans e₀', e₁.symm.trans e₁', e₂.symm.trans e₂'⟩

/-- The three edges of a triangle as its subsets of two vertices. -/
theorem eq_edge_of_subset {x y z : V} (hxy : x < y) (hyz : y < z) {e : Finset V}
    (he : e ⊆ {x, y, z}) (h2 : e.card = 2) : e = {x, y} ∨ e = {y, z} ∨ e = {x, z} := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at he
  obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := he <;>
    first
      | exact absurd rfl hpq
      | simp [Finset.pair_comm]

/-- Two lists of objects that give one label to a triangle agree on its edges. -/
theorem HasEdges.obj_eq {o o' : Finset V → B} {t : Finset V} {l : Label ω k}
    (ho : HasEdges o t l) (ho' : HasEdges o' t l) {e : Finset V} (he : e ⊆ t) (h2 : e.card = 2) :
    o e = o' e := by
  obtain ⟨x, y, z, hxy, hyz, rfl, g, rfl⟩ := ho
  obtain ⟨x', y', z', hxy', hyz', e', g', hg⟩ := ho'
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_triple_eq hxy hyz hxy' hyz' e'
  have hg' := congrArg (fun l : Label ω k => match l with
    | .inr (.inl ⟨A, X, Y, _⟩) => some (A, X, Y)
    | _ => none) hg
  simp only [Option.some.injEq, Prod.mk.injEq] at hg'
  rcases eq_edge_of_subset hxy hyz he h2 with rfl | rfl | rfl
  exacts [hg'.1, hg'.2.1, hg'.2.2]

/-- Only the objects on the edges count. -/
theorem HasEdges.congr {o o' : Finset V → B} {t : Finset V} {l : Label ω k} (ho : HasEdges o t l)
    (heq : ∀ e ⊆ t, e.card = 2 → o e = o' e) : HasEdges o' t l := by
  obtain ⟨x, y, z, hxy, hyz, rfl, g, hg⟩ := ho
  refine ⟨x, y, z, hxy, hyz, rfl, ?_⟩
  rw [← heq {x, y} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hxy.ne),
    ← heq {y, z} (by simp) (Finset.card_pair hyz.ne),
    ← heq {x, z} (by simp [Finset.insert_subset_iff]) (Finset.card_pair (hxy.trans hyz).ne)]
  exact ⟨g, hg⟩

/-- A tetrahedron has four vertices. -/
theorem card_four {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2
    ⟨b, c, d, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩]
  simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]

/-- A tetrahedron has one increasing listing. -/
theorem eq_of_quadruple_eq {a b c d a' b' c' d' : V} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (e : ({a, b, c, d} : Finset V) = {a', b', c', d'}) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := orderEmbOfFin_four hab hbc hcd rfl (card_four hab hbc hcd)
  obtain ⟨e₀', e₁', e₂', e₃'⟩ := orderEmbOfFin_four hab' hbc' hcd' e (card_four hab hbc hcd)
  exact ⟨e₀.symm.trans e₀', e₁.symm.trans e₁', e₂.symm.trans e₂', e₃.symm.trans e₃'⟩

/-- The four triangles of a tetrahedron as its subsets of three vertices. -/
theorem eq_face_of_subset {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) {t : Finset V}
    (ht : t ⊆ {a, b, c, d}) (h3 : t.card = 3) :
    t = {b, c, d} ∨ t = {a, c, d} ∨ t = {a, b, d} ∨ t = {a, b, c} := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (({a, b, c, d} : Finset V) \ t).card = 1 by
    rw [Finset.card_sdiff_of_subset ht, card_four hab hbc hcd, h3])
  obtain ⟨hvs, hvt⟩ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  have e : t = ({a, b, c, d} : Finset V).erase v := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨?_, ht hx⟩) ?_
    · rintro rfl
      exact hvt hx
    · rw [Finset.card_erase_of_mem hvs, card_four hab hbc hcd, h3]
  obtain ⟨r₀, r₁, r₂, r₃⟩ := erase_four hab hbc hcd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
  rcases hvs with rfl | rfl | rfl | rfl
  exacts [.inl (e.trans r₀), .inr (.inl (e.trans r₁)), .inr (.inr (.inl (e.trans r₂))),
    .inr (.inr (.inr (e.trans r₃)))]

variable {f g : Finset V → Label ω k} {s : Finset V} {τ τ' : TetLabel ω}

/-- The labels named by a listing. -/
theorem HasFaces.faces (hf : HasFaces f s τ) {a b c d : V} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hs : s = {a, b, c, d}) :
    f {b, c, d} = .ofTri τ.t₁₂₃ ∧ f {a, c, d} = .ofTri τ.t₀₂₃ ∧ f {a, b, d} = .ofTri τ.t₀₁₃ ∧
      f {a, b, c} = .ofTri τ.t₀₁₂ := by
  obtain ⟨a', b', c', d', hab', hbc', hcd', hs', he⟩ := hf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_quadruple_eq hab hbc hcd hab' hbc' hcd' (hs ▸ hs')
  exact he

/-- Only the labels of the triangles of `s` count. -/
theorem HasFaces.congr (hf : HasFaces f s τ) (hfg : ∀ t ⊆ s, t.card = 3 → f t = g t) :
    HasFaces g s τ := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩ := hf
  refine ⟨a, b, c, d, hab, hbc, hcd, rfl, ?_, ?_, ?_, ?_⟩
  · rw [← hfg _ (by simp) (Finset.card_eq_three.2
      ⟨b, c, d, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩), h₀]
  · rw [← hfg _ (by simp [Finset.insert_subset_iff]) (Finset.card_eq_three.2
      ⟨a, c, d, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne, hcd.ne, rfl⟩), h₁]
  · rw [← hfg _ (by simp [Finset.insert_subset_iff]) (Finset.card_eq_three.2
      ⟨a, b, d, hab.ne, ((hab.trans hbc).trans hcd).ne, (hbc.trans hcd).ne, rfl⟩), h₂]
  · rw [← hfg _ (by simp [Finset.insert_subset_iff]) (Finset.card_eq_three.2
      ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩), h₃]

/-- A labelling names at most one state. -/
theorem HasFaces.unique (hf : HasFaces f s τ) (hf' : HasFaces f s τ') : τ = τ' := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hs, h₀, h₁, h₂, h₃⟩ := hf
  obtain ⟨g₀, g₁, g₂, g₃⟩ := hf'.faces hab hbc hcd hs
  obtain ⟨p, q, r, x, y, z, f₁, f₂, f₃, f₄⟩ := τ
  obtain ⟨p', q', r', x', y', z', k₁, k₂, k₃, k₄⟩ := τ'
  cases h₀.symm.trans g₀
  cases h₁.symm.trans g₁
  cases h₂.symm.trans g₂
  cases h₃.symm.trans g₃
  rfl

/-- The faces of a fitting state fit, in some labelling that names it. -/
theorem FitsTet.exists_hasFaces {R : Choice ω V} (hτ : FitsTet R s τ) :
    ∃ f : Finset V → Label ω k, HasFaces f s τ ∧ ∀ t ⊆ s, t.card = 3 → Fits R t (f t) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, k₀, k₁, k₂, k₃⟩ := hτ
  classical
  let f : Finset V → Label ω k := fun t =>
    if a ∉ t then .ofTri τ.t₁₂₃ else if b ∉ t then .ofTri τ.t₀₂₃
    else if c ∉ t then .ofTri τ.t₀₁₃ else .ofTri τ.t₀₁₂
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have h₀ : f {b, c, d} = .ofTri τ.t₁₂₃ := by simp [f, hab.ne, hac.ne, (hac.trans hcd).ne]
  have h₁ : f {a, c, d} = .ofTri τ.t₀₂₃ := by simp [f, hab.ne', hbc.ne, hbd.ne]
  have h₂ : f {a, b, d} = .ofTri τ.t₀₁₃ := by simp [f, hac.ne', hbc.ne', hcd.ne]
  have h₃ : f {a, b, c} = .ofTri τ.t₀₁₂ := by simp [f]
  refine ⟨f, ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩, fun t ht h3 => ?_⟩
  rcases eq_face_of_subset hab hbc hcd ht h3 with rfl | rfl | rfl | rfl
  exacts [h₀ ▸ k₀, h₁ ▸ k₁, h₂ ▸ k₂, h₃ ▸ k₃]

/-- A named state fits when its triangles do. -/
theorem HasFaces.fitsTet {R : Choice ω V} (hf : HasFaces f s τ)
    (hR : ∀ t ⊆ s, t.card = 3 → Fits R t (f t)) : FitsTet R s τ := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩ := hf
  have key : ∀ (t : Finset V) {A X Y : B} (g : ω.hom A X Y), t ⊆ {a, b, c, d} → t.card = 3 →
      f t = .ofTri g → FitsTri R t g.1 := fun t _ _ _ g ht h3 e => by
    have := hR t ht h3
    rwa [e] at this
  refine ⟨a, b, c, d, hab, hbc, hcd, rfl, ?_, ?_, ?_, ?_⟩
  · exact key _ _ (by simp)
      (Finset.card_eq_three.2 ⟨b, c, d, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩) h₀
  · exact key _ _ (by simp [Finset.insert_subset_iff]) (Finset.card_eq_three.2
      ⟨a, c, d, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne, hcd.ne, rfl⟩) h₁
  · exact key _ _ (by simp [Finset.insert_subset_iff]) (Finset.card_eq_three.2
      ⟨a, b, d, hab.ne, ((hab.trans hbc).trans hcd).ne, (hbc.trans hcd).ne, rfl⟩) h₂
  · exact key _ _ (by simp [Finset.insert_subset_iff])
      (Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩) h₃

/-- **Triangle labels with common objects on their edges name a state.** -/
theorem exists_hasFaces {o : Finset V → B} (hs : s.card = 4)
    (hf : ∀ t ⊆ s, t.card = 3 → HasEdges o t (f t)) : ∃ τ : TetLabel ω, HasFaces f s τ := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_lt_lt_lt_eq hs
  have tri : ∀ {x y z : V}, x < y → y < z → ({x, y, z} : Finset V) ⊆ {a, b, c, d} →
      ∃ g : ω.hom (o {x, y}) (o {y, z}) (o {x, z}), f {x, y, z} = .ofTri g := by
    intro x y z hxy hyz hsub
    obtain ⟨x', y', z', hxy', hyz', e, g, hg⟩ :=
      hf _ hsub (Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩)
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_triple_eq hxy hyz hxy' hyz' e
    exact ⟨g, hg⟩
  obtain ⟨g₀, e₀⟩ := tri hbc hcd (by simp)
  obtain ⟨g₁, e₁⟩ := tri (hab.trans hbc) hcd (by simp [Finset.insert_subset_iff])
  obtain ⟨g₂, e₂⟩ := tri hab (hbc.trans hcd) (by simp [Finset.insert_subset_iff])
  obtain ⟨g₃, e₃⟩ := tri hab hbc (by simp [Finset.insert_subset_iff])
  exact ⟨⟨_, _, _, _, _, _, g₃, g₁, g₀, g₂⟩, a, b, c, d, hab, hbc, hcd, rfl, e₀, e₁, e₂, e₃⟩

/-- **States on the five tetrahedra of a 4-simplex are the faces of one on it.** -/
theorem exists_pentLabel {a b c d e : V} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    {τ₀ τ₁ τ₂ τ₃ τ₄ : TetLabel ω} (h₀ : HasFaces f {b, c, d, e} τ₀)
    (h₁ : HasFaces f {a, c, d, e} τ₁) (h₂ : HasFaces f {a, b, d, e} τ₂)
    (h₃ : HasFaces f {a, b, c, e} τ₃) (h₄ : HasFaces f {a, b, c, d} τ₄) :
    ∃ Q : PentLabel ω, Q.face₀ = τ₀ ∧ Q.face₁ = τ₁ ∧ Q.face₂ = τ₂ ∧ Q.face₃ = τ₃ ∧
      Q.face₄ = τ₄ := by
  obtain ⟨p₀, q₀, r₀, s₀⟩ := h₀.faces hbc hcd hde rfl
  obtain ⟨p₁, q₁, r₁, s₁⟩ := h₁.faces (hab.trans hbc) hcd hde rfl
  obtain ⟨p₂, q₂, r₂, s₂⟩ := h₂.faces hab (hbc.trans hcd) hde rfl
  obtain ⟨p₃, q₃, r₃, s₃⟩ := h₃.faces hab hbc (hcd.trans hde) rfl
  obtain ⟨p₄, q₄, r₄, s₄⟩ := h₄.faces hab hbc hcd rfl
  obtain ⟨A₀, B₀, C₀, D₀, E₀, G₀, f₀₁, f₀₂, f₀₃, f₀₄⟩ := τ₀
  obtain ⟨A₁, B₁, C₁, D₁, E₁, G₁, f₁₁, f₁₂, f₁₃, f₁₄⟩ := τ₁
  obtain ⟨A₂, B₂, C₂, D₂, E₂, G₂, f₂₁, f₂₂, f₂₃, f₂₄⟩ := τ₂
  obtain ⟨A₃, B₃, C₃, D₃, E₃, G₃, f₃₁, f₃₂, f₃₃, f₃₄⟩ := τ₃
  obtain ⟨A₄, B₄, C₄, D₄, E₄, G₄, f₄₁, f₄₂, f₄₃, f₄₄⟩ := τ₄
  cases s₃.symm.trans s₄
  cases s₂.symm.trans r₄
  cases r₂.symm.trans r₃
  cases s₁.symm.trans q₄
  cases r₁.symm.trans q₃
  cases q₁.symm.trans q₂
  cases s₀.symm.trans p₄
  cases r₀.symm.trans p₃
  cases q₀.symm.trans p₂
  cases p₀.symm.trans p₁
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The triangles of a named state have common objects on their edges. -/
theorem HasFaces.exists_hasEdges (hf : HasFaces f s τ) :
    ∃ o : Finset V → B, ∀ t ⊆ s, t.card = 3 → HasEdges o t (f t) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩ := hf
  classical
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  let o : Finset V → B := fun e =>
    if a ∈ e then if b ∈ e then τ.o₀₁ else if c ∈ e then τ.o₀₂ else τ.o₀₃
    else if b ∈ e then if c ∈ e then τ.o₁₂ else τ.o₁₃ else τ.o₂₃
  have e₀₁ : o {a, b} = τ.o₀₁ := by simp [o]
  have e₀₂ : o {a, c} = τ.o₀₂ := by simp [o, hab.ne', hbc.ne]
  have e₀₃ : o {a, d} = τ.o₀₃ := by simp [o, hab.ne', hbd.ne, hac.ne', hcd.ne]
  have e₁₂ : o {b, c} = τ.o₁₂ := by simp [o, hab.ne, hac.ne]
  have e₁₃ : o {b, d} = τ.o₁₃ := by simp [o, hab.ne, had.ne, hbc.ne', hcd.ne]
  have e₂₃ : o {c, d} = τ.o₂₃ := by simp [o, hac.ne, had.ne, hbc.ne, hbd.ne]
  refine ⟨o, fun t ht h3 => ?_⟩
  rcases eq_face_of_subset hab hbc hcd ht h3 with rfl | rfl | rfl | rfl
  · refine ⟨b, c, d, hbc, hcd, rfl, ?_⟩
    rw [e₁₂, e₂₃, e₁₃]
    exact ⟨_, h₀⟩
  · refine ⟨a, c, d, hac, hcd, rfl, ?_⟩
    rw [e₀₂, e₂₃, e₀₃]
    exact ⟨_, h₁⟩
  · refine ⟨a, b, d, hab, hbd, rfl, ?_⟩
    rw [e₀₁, e₁₃, e₀₃]
    exact ⟨_, h₂⟩
  · refine ⟨a, b, c, hab, hbc, rfl, ?_⟩
    rw [e₀₁, e₁₂, e₀₂]
    exact ⟨_, h₃⟩

/-- The five vertices of a 4-simplex in order. -/
theorem exists_five_eq {s : Finset V} (hs : s.card = 5) :
    ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ s = {a, b, c, d, e} := by
  set v := s.orderEmbOfFin hs
  refine ⟨v 0, v 1, v 2, v 3, v 4, v.strictMono (by decide), v.strictMono (by decide),
    v.strictMono (by decide), v.strictMono (by decide), ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ s hs,
    show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} from by decide]
  simp only [Finset.image_insert, Finset.image_singleton, v]

/-- The five faces of a 4-simplex, listed by the omitted vertex. -/
theorem erase_orderEmbOfFin_five {a b c d e : V} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) : ∃ h5 : ({a, b, c, d, e} : Finset V).card = 5, ∀ i : Fin 5,
      ({a, b, c, d, e} : Finset V).erase (({a, b, c, d, e} : Finset V).orderEmbOfFin h5 i) =
        ![{b, c, d, e}, {a, c, d, e}, {a, b, d, e}, {a, b, c, e}, {a, b, c, d}] i := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have hce := hcd.trans hde
  have hne : a ∉ ({b, c, d, e} : Finset V) := by
    simp [hab.ne, hac.ne, (hac.trans hcd).ne, ((hac.trans hcd).trans hde).ne]
  have h5 : ({a, b, c, d, e} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem hne, card_four hbc hcd hde]
  refine ⟨h5, fun i => ?_⟩
  have hm : StrictMono ![a, b, c, d, e] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [hab, hbc, hcd, hde]
  rw [← Finset.orderEmbOfFin_unique h5 (f := ![a, b, c, d, e])
    (fun i => by fin_cases i <;> simp) hm]
  fin_cases i <;> ext v <;>
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    grind

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (R : Choice ω V) (σ : Finset V → ℤˣ)

open scoped Classical in
/-- **The weight of a tetrahedron** is one if its state is the one named by its triangles. -/
theorem weight_tetrahedron (f : Finset V → Label ω k) (hs : s.card = 4) :
    weight h S R σ f s = if ∃ τ i, f s = .ofTet τ i ∧ HasFaces f s τ then 1 else 0 := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_lt_lt_lt_eq hs
  obtain ⟨e₀, e₁, e₂, e₃⟩ := orderEmbOfFin_four hab hbc hcd rfl hs
  obtain ⟨r₀, r₁, r₂, r₃⟩ := erase_four hab hbc hcd
  rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hs]
  simp only [e₀, e₁, e₂, e₃, r₀, r₁, r₂, r₃]
  rcases hf : f {a, b, c, d} with l | l | ⟨τ, i⟩
  · exact (if_neg fun ⟨_, _, e, _⟩ => by cases e).symm
  · exact (if_neg fun ⟨_, _, e, _⟩ => by cases e).symm
  · refine if_congr ⟨fun he => ⟨τ, i, rfl, a, b, c, d, hab, hbc, hcd, rfl, he⟩, ?_⟩ rfl rfl
    rintro ⟨τ', i', e, hτ⟩
    cases e
    exact hτ.faces hab hbc hcd rfl

/-- A tetrahedron of non-zero weight carries the state named by its triangles. -/
theorem exists_hasFaces_of_weight_ne_zero {f : Finset V → Label ω k} (hs : s.card = 4)
    (hw : weight h S R σ f s ≠ 0) : ∃ τ i, f s = .ofTet τ i ∧ HasFaces f s τ := by
  classical
  rw [weight_tetrahedron h S R σ f hs] at hw
  by_contra hn
  exact hw (if_neg hn)

/-- **The weight of a 4-simplex from its five faces.** -/
theorem weightWith_five (Φ : Finset V → Frame h S ω) {a b c d e : V} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) :
    weightWith h S R Φ σ f {a, b, c, d, e} =
      pentWeightWith h S (decide (σ {a, b, c, d, e} = 1))
        ![Φ {b, c, d, e}, Φ {a, c, d, e}, Φ {a, b, d, e}, Φ {a, b, c, e}, Φ {a, b, c, d}]
        ![f {b, c, d, e}, f {a, c, d, e}, f {a, b, d, e}, f {a, b, c, e}, f {a, b, c, d}] := by
  obtain ⟨h5, he⟩ := erase_orderEmbOfFin_five hab hbc hcd hde
  rw [weightWith, dif_pos h5]
  simp only [he]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

end DouglasReutter.Locality
