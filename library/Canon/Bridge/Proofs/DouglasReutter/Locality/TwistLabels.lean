/-
The bijection of labels of a twisted change of order, and the twisted frames.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Twist

/-!
# Twisted labels

A twist of the tetrahedra carries a state on a moved tetrahedron to one named by the twisted
labels of its triangles and exchanges the two associator spaces, linearly and keeping the
pairing.  The labels that fit then correspond bijectively on all simplices, and the images of
the dual bases give frames at the moved tetrahedra.

* `DouglasReutter.Locality.Twist.Pattern.TetTwist`: twists of tetrahedra.
* `DouglasReutter.Locality.Twist.Pattern.TetTwist.label`: the bijection of labels.
* `DouglasReutter.Locality.Twist.Pattern.TetTwist.exists_frame`: the twisted frames.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P} {T : Twist h S}
  {ω : Palette M} 
  {V : Type*} [LinearOrder V] {K : T.Pattern V} {R : Choice ω V}

variable (h) (S) in
/-- The dual basis in the negative space. -/
noncomputable def TetLabel.dualBasis (τ : TetLabel ω) :
    Module.Basis (Fin (Module.finrank k (τ.left ⟶ τ.right))) k (τ.right ⟶ τ.left) :=
  have := h.isPerfPair_tracePairing S τ.right τ.left
  have : FiniteDimensional k (τ.left ⟶ τ.right) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  (τ.posBasis h).dualBasis.map (h.tracePairing S τ.right τ.left).toPerfPair.symm

/-- The dual basis is the dual family. -/
theorem TetLabel.dualBasis_apply (τ : TetLabel ω)
    (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) :
    τ.dualBasis h S i = τ.dualFamily h S i := by
  rw [TetLabel.dualBasis, Module.Basis.map_apply, Module.Basis.coe_dualBasis]
  rfl

namespace Twist.Pattern

omit [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] in
/-- Forgetting the palette is injective. -/
theorem rawTri_injective {ρ : Palette M} : Function.Injective (rawTri (ρ := ρ)) := by
  rintro ⟨A, X, Y, g, hg⟩ ⟨A', X', Y', g', hg'⟩ e
  cases e
  rfl

/-- **The labels of fitting edges and triangles go injectively.** -/
theorem low_injOn (hR : R.IsComplete) {s : Finset V} (hs : s.card = 2 ∨ s.card = 3) :
    Set.InjOn (K.low s) {l : Label ω k | Fits R s l} := by
  rintro (a | ⟨A, X, Y, f⟩ | ⟨τ, i⟩) hl (b | ⟨A', X', Y', f'⟩ | ⟨τ', i'⟩) hl' e
  case inl.inl =>
    have := congrArg (K.edge s) (congrArg Subtype.val (Sum.inl.inj e))
    simp only [K.edge_edge] at this
    rw [Subtype.ext this]
  case inr.inl.inr.inl =>
    by_cases hm : K.moved s
    · rw [low, if_pos hm, low, if_pos hm] at e
      have e' := congrArg rawTri (Sum.inl.inj (Sum.inr.inj e))
      simp only [triLabel, rawTri] at e'
      obtain ⟨rfl, rfl, rfl⟩ := T.obj_inj (congrArg (·.1) e') (congrArg (·.2.1) e')
        (congrArg (·.2.2.1) e')
      have hff : T.map f.1 = T.map f'.1 := by simpa [mapHom] using e'
      have hf : FitsTri R s f.1 := hl
      obtain ⟨x, y, z, hxy, hyz, rfl, hA, hX, hY, hfR⟩ := hf
      obtain ⟨-, -, -, hfR'⟩ := (show FitsTri R _ f'.1 from hl').mem hxy hyz
      have hsf := ω.simple_of_mem f.2
      obtain ⟨g, -, hu⟩ := hR.2 x y z hxy hyz A hA X hX Y hY f.1 hsf
      have h₁ := hu f.1 ⟨hfR, ⟨Iso.refl _⟩⟩
      have h₂ := hu f'.1 ⟨hfR', (T.iso_iff hsf (ω.simple_of_mem f'.2)).1 ⟨eqToIso hff⟩⟩
      rw [Subtype.ext (h₁.trans h₂.symm)]
    · rw [low, if_neg hm, low, if_neg hm] at e
      exact Label.map_injective _ e
  case inr.inr.inr.inr =>
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hl
    rw [card_four hab hbc hcd] at hs
    omega
  all_goals
    simp only [low] at e
    first
      | (split_ifs at e <;> simp [Label.map] at e)
      | simp [Label.map] at e

/-- **Every fitting label of an edge or a triangle is an image.** -/
theorem exists_low_eq {s : Finset V} (hs : s.card = 2 ∨ s.card = 3)
    {l' : Label (T.palette ω) k} (hl : Fits (K.choice R) (s.image K.perm) l') :
    ∃ l, Fits R s l ∧ K.low s l = l' := by
  rcases l' with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩
  · obtain ⟨hc, W, hW, hWa⟩ := hl
    rw [K.image_symm_image] at hW hWa
    rw [Finset.card_image_of_injective _ K.perm.injective] at hc
    exact ⟨.inl ⟨W, R.obj_subset _ hW⟩, ⟨hc, hW⟩, congrArg Sum.inl (Subtype.ext hWa)⟩
  · obtain ⟨x', y', z', hxy', hyz', him, hA, hX, hY, hg⟩ := hl
    change g.1 ∈ ite _ _ _ at hg
    rw [K.image_symm_image] at hg
    by_cases hm : K.moved s
    · rw [if_pos hm] at hg
      obtain ⟨-, l, hfit, he⟩ := hg
      refine ⟨.inr (.inl l), hfit, ?_⟩
      rw [low, if_pos hm]
      exact congrArg (fun t => (Sum.inr (Sum.inl t) : Label _ k)) (rawTri_injective he)
    · rw [if_neg hm] at hg
      have hs' : s = {K.perm.symm x', K.perm.symm y', K.perm.symm z'} := by
        rw [← K.image_symm_image s, him]
        simp
      have hp : ∀ v ∈ ({x', y', z'} : Finset V), K.perm.symm v ∈ s := fun v hv => by
        rw [← K.image_symm_image s, him]
        exact Finset.mem_image_of_mem _ hv
      have hlt : ∀ p q, p ∈ ({x', y', z'} : Finset V) → q ∈ ({x', y', z'} : Finset V) → p < q →
          K.perm.symm p < K.perm.symm q := fun p q hp' hq' hpq =>
        ((K.strictMonoOn hm).lt_iff_lt (hp p hp') (hp q hq')).1 (by simpa using hpq)
      have hobj : ∀ p q, p ∈ ({x', y', z'} : Finset V) → q ∈ ({x', y', z'} : Finset V) →
          ∀ W ∈ (K.choice R).obj {p, q}, W ∈ R.obj {K.perm.symm p, K.perm.symm q} := by
        rintro p q hp' hq' _ ⟨W, hW, rfl⟩
        have hsub : ({p, q} : Finset V).image K.perm.symm ⊆ s := by
          simp [Finset.insert_subset_iff, hp p hp', hp q hq']
        rw [edge, if_neg (mt (K.moved_mono hsub) hm)]
        simpa using hW
      refine ⟨.ofTri ⟨g.1, R.hom_subset _ _ _ _ hg⟩, ⟨_, _, _, hlt x' y' (by simp) (by simp) hxy',
        hlt y' z' (by simp) (by simp) hyz', hs', hobj x' y' (by simp) (by simp) A hA,
        hobj y' z' (by simp) (by simp) X hX, hobj x' z' (by simp) (by simp) Y hY, hg⟩, ?_⟩
      rw [low, if_neg hm]
      rfl
  · obtain ⟨a, b, c, d, hab, hbc, hcd, he, -⟩ := hl
    have := congrArg Finset.card he
    rw [Finset.card_image_of_injective _ K.perm.injective, card_four hab hbc hcd] at this
    omega

/-- **The objects before the change of a triangle with objects after it.** -/
theorem hasEdges_of_low {t : Finset V} {A X Y : B} {g : ω.hom A X Y}
    (hg : FitsTri R t g.1) {o' : Finset V → B}
    (ho' : HasEdges o' (t.image K.perm) (K.low t (.ofTri g : Label ω k))) :
    HasEdges (fun e => K.edge e (o' (e.image K.perm))) t (.ofTri g : Label ω k) := by
  obtain ⟨x, y, z, hxy, hyz, rfl, -⟩ := hg
  have hne₁ : ({y, z} : Finset V) ≠ {x, y} := fun e => by
    have : x ∈ ({y, z} : Finset V) := e ▸ Finset.mem_insert_self x {y}
    simp [hxy.ne, (hxy.trans hyz).ne] at this
  have hne₂ : ({x, z} : Finset V) ≠ {x, y} := fun e => by
    have : z ∈ ({x, y} : Finset V) := e ▸ by simp
    simp [hyz.ne', (hxy.trans hyz).ne'] at this
  have hne₃ : ({x, z} : Finset V) ≠ {y, z} := fun e => by
    have : x ∈ ({y, z} : Finset V) := e ▸ Finset.mem_insert_self x {z}
    simp [hxy.ne, (hxy.trans hyz).ne] at this
  let o : Finset V → B := fun e => if e = {x, y} then A else if e = {y, z} then X else Y
  have hl := K.exists_listing (k := k) hxy hyz (g := g) (o := o)
    (o' := fun e => K.edge (e.image K.perm.symm) (o (e.image K.perm.symm)))
    (fun e _ _ => by rw [K.image_symm_image]) (by simp [o]) (by simp [o, hne₁])
    (by simp [o, hne₂, hne₃])
  have ho : HasEdges o ({x, y, z} : Finset V) (.ofTri g : Label ω k) := by
    refine ⟨x, y, z, hxy, hyz, rfl, ?_⟩
    rw [show o {x, y} = A from if_pos rfl,
      show o {y, z} = X from (if_neg hne₁).trans (if_pos rfl),
      show o {x, z} = Y from (if_neg hne₂).trans (if_neg hne₃)]
    exact ⟨g, rfl⟩
  refine ho.congr fun e he h2 => ?_
  rw [← hl.obj_eq ho' (Finset.image_subset_image he)
    (by rw [Finset.card_image_of_injective _ K.perm.injective, h2]), K.image_symm_image,
    K.edge_edge]

variable (K R)

/-- A twist of the tetrahedra: the state named by the twisted triangles, and the exchange of the
associator spaces, keeping the pairing. -/
structure TetTwist where
  /-- The state of a moved tetrahedron. -/
  tet : TetLabel ω → TetLabel (T.palette ω)
  /-- The old negative space is the new positive one. -/
  pos (τ : TetLabel ω) : (τ.right ⟶ τ.left) ≃ₗ[k] ((tet τ).left ⟶ (tet τ).right)
  /-- The old positive space is the new negative one. -/
  neg (τ : TetLabel ω) : (τ.left ⟶ τ.right) ≃ₗ[k] ((tet τ).right ⟶ (tet τ).left)
  pairing (τ : TetLabel ω) (α : τ.left ⟶ τ.right) (β : τ.right ⟶ τ.left) :
    h.tracePairing S (tet τ).right (tet τ).left (neg τ α) (pos τ β) =
      h.tracePairing S τ.right τ.left β α
  faces {f : Finset V → Label ω k} {s : Finset V} {τ : TetLabel ω} : K.moved s →
    HasFaces f s τ → (∀ t ⊆ s, t.card = 3 → Fits R t (f t)) →
      HasFaces (fun t => K.low (t.image K.perm.symm) (f (t.image K.perm.symm)))
        (s.image K.perm) (tet τ)

namespace TetTwist

variable {K R} (Θ : K.TetTwist R)

/-- The state of a tetrahedron after the change. -/
noncomputable def state (s : Finset V) (τ : TetLabel ω) : TetLabel (T.palette ω) :=
  if K.moved s then Θ.tet τ else τ.map (T.le_palette ω)

/-- The change keeps the dimension of the positive space. -/
theorem finrank_tet (τ : TetLabel ω) :
    Module.finrank k (τ.left ⟶ τ.right) =
      Module.finrank k ((Θ.tet τ).left ⟶ (Θ.tet τ).right) := by
  rw [← (Θ.pos τ).finrank_eq, Module.finrank_eq_card_basis (τ.dualBasis h S), Fintype.card_fin]

/-- The change keeps the dimension at every tetrahedron. -/
theorem finrank_state (s : Finset V) (τ : TetLabel ω) :
    Module.finrank k (τ.left ⟶ τ.right) =
      Module.finrank k ((Θ.state s τ).left ⟶ (Θ.state s τ).right) := by
  have hst : ∀ x, Θ.state s τ = x →
      Module.finrank k ((Θ.state s τ).left ⟶ (Θ.state s τ).right) =
        Module.finrank k (x.left ⟶ x.right) := by
    rintro x rfl
    rfl
  by_cases hm : K.moved s
  · exact (Θ.finrank_tet τ).trans (hst _ (if_pos hm)).symm
  · exact (hst _ (if_neg hm)).symm

/-- **The label that a simplex gets.** -/
noncomputable def label (s : Finset V) : Label ω k → Label (T.palette ω) k
  | .inr (.inr ⟨τ, i⟩) => .ofTet (Θ.state s τ) (Fin.cast (Θ.finrank_state s τ) i)
  | l => K.low s l

/-- The labels after the change. -/
noncomputable def push (f : Finset V → Label ω k) (t : Finset V) :
    Label (T.palette ω) k :=
  Θ.label (t.image K.perm.symm) (f (t.image K.perm.symm))

/-- Below dimension three the labels are changed as edges and triangles. -/
theorem label_eq_low {s : Finset V} (hs : s.card = 2 ∨ s.card = 3) {l : Label ω k}
    (hl : Fits R s l) : Θ.label s l = K.low s l := by
  rcases l with a | t | ⟨τ, i⟩
  · rfl
  · rfl
  · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hl
    rw [card_four hab hbc hcd] at hs
    omega

/-- **The state of a tetrahedron after the change is named by the new labels.** -/
theorem hasFaces_push {f : Finset V → Label ω k} {s : Finset V} {τ : TetLabel ω}
    (hf : HasFaces f s τ) (hfit : ∀ t ⊆ s, t.card = 3 → Fits R t (f t)) :
    HasFaces (Θ.push f) (s.image K.perm) (Θ.state s τ) := by
  have hsub : ∀ t : Finset V, t ⊆ s.image K.perm → t.card = 3 →
      Θ.push f t = K.low (t.image K.perm.symm) (f (t.image K.perm.symm)) := fun t ht h3 => by
    have hc : (t.image K.perm.symm).card = 3 := by
      rw [Finset.card_image_of_injective _ K.perm.symm.injective, h3]
    exact Θ.label_eq_low (Or.inr hc)
      (hfit _ (K.image_symm_image s ▸ Finset.image_subset_image ht) hc)
  by_cases hm : K.moved s
  · rw [state, if_pos hm]
    exact (Θ.faces hm hf hfit).congr fun t ht h3 => (hsub t ht h3).symm
  · rw [state, if_neg hm]
    refine HasFaces.congr ?_ fun t ht h3 => (hsub t ht h3).symm
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩ := hf
    have hmono := K.strictMonoOn hm
    refine ⟨K.perm a, K.perm b, K.perm c, K.perm d, hmono (by simp) (by simp) hab,
      hmono (by simp) (by simp) hbc, hmono (by simp) (by simp) hcd, by simp, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply, h₀, h₁, h₂,
        h₃, low]
      rw [if_neg fun hc => hm (K.moved_mono (by simp [Finset.insert_subset_iff]) hc)]
      rfl

/-- **The new labels name the new state only if the old ones name the old.** -/
theorem hasFaces_of_push (hR : R.IsComplete) {f : Finset V → Label ω k} {s : Finset V}
    {τ : TetLabel ω} (hτ : FitsTet R s τ) (hfit : ∀ t ⊆ s, t.card = 3 → Fits R t (f t))
    (hf : HasFaces (Θ.push f) (s.image K.perm) (Θ.state s τ)) : HasFaces f s τ := by
  obtain ⟨f₁, hf₁, hfit₁⟩ := hτ.exists_hasFaces (k := k)
  obtain ⟨a, b, c, d, hab, hbc, hcd, hs, e₀, e₁, e₂, e₃⟩ := Θ.hasFaces_push hf₁ hfit₁
  obtain ⟨g₀, g₁, g₂, g₃⟩ := hf.faces hab hbc hcd hs
  refine hf₁.congr fun t ht h3 => ?_
  have hpush : Θ.push f₁ (t.image K.perm) = Θ.push f (t.image K.perm) := by
    rcases eq_face_of_subset hab hbc hcd (hs ▸ Finset.image_subset_image ht)
      (by rw [Finset.card_image_of_injective _ K.perm.injective, h3]) with e | e | e | e <;>
      rw [e]
    exacts [e₀.trans g₀.symm, e₁.trans g₁.symm, e₂.trans g₂.symm, e₃.trans g₃.symm]
  simp only [push, K.image_symm_image] at hpush
  rw [Θ.label_eq_low (Or.inr h3) (hfit₁ t ht h3), Θ.label_eq_low (Or.inr h3) (hfit t ht h3)]
    at hpush
  exact K.low_injOn hR (Or.inr h3) (hfit₁ t ht h3) (hfit t ht h3) hpush

/-- A fitting state is known from the one after the change. -/
theorem eq_of_state_eq (hR : R.IsComplete) {s : Finset V} {τ τ' : TetLabel ω}
    (hτ : FitsTet R s τ) (hτ' : FitsTet R s τ') (e : Θ.state s τ = Θ.state s τ') : τ = τ' := by
  obtain ⟨f, hf, hfit⟩ := hτ.exists_hasFaces (k := k)
  exact hf.unique (Θ.hasFaces_of_push hR hτ' hfit (e ▸ Θ.hasFaces_push hf hfit))

/-- **The fitting labels go injectively.** -/
theorem label_injOn (hR : R.IsComplete) {s : Finset V} (h2 : 2 ≤ s.card) (h4 : s.card ≤ 4) :
    Set.InjOn (Θ.label s) {l : Label ω k | Fits R s l} := by
  intro l hl l' hl' e
  by_cases hc : s.card = 4
  · have key : ∀ m : Label ω k, Fits R s m → ∃ τ i, m = .ofTet τ i := by
      rintro (a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩) hm
      · exact absurd hm.1 (by omega)
      · obtain ⟨x, y, z, hxy, hyz, rfl, -⟩ := hm
        have := Finset.card_le_three (a := x) (b := y) (c := z)
        omega
      · exact ⟨τ, i, rfl⟩
    obtain ⟨τ, i, rfl⟩ := key l hl
    obtain ⟨τ', i', rfl⟩ := key l' hl'
    simp only [label, Sum.inr.injEq, Sigma.mk.injEq] at e
    obtain rfl := Θ.eq_of_state_eq hR hl hl' e.1
    obtain rfl : i = i' := Fin.cast_injective _ (eq_of_heq e.2)
    rfl
  · rw [Θ.label_eq_low (by omega) hl, Θ.label_eq_low (by omega) hl'] at e
    exact K.low_injOn hR (by omega) hl hl' e

/-- **Every fitting label is an image.** -/
theorem exists_label_eq {s : Finset V} (h2 : 2 ≤ s.card) (h4 : s.card ≤ 4)
    {l' : Label (T.palette ω) k} (hl' : Fits (K.choice R) (s.image K.perm) l') :
    ∃ l, Fits R s l ∧ Θ.label s l = l' := by
  by_cases hc : s.card = 4
  swap
  · obtain ⟨l, hl, rfl⟩ := K.exists_low_eq (by omega) hl'
    exact ⟨l, hl, Θ.label_eq_low (by omega) hl⟩
  obtain ⟨τ', i', rfl⟩ : ∃ τ i, l' = .ofTet τ i := by
    rcases l' with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩
    · have := hl'.1
      rw [Finset.card_image_of_injective _ K.perm.injective] at this
      omega
    · obtain ⟨x, y, z, hxy, hyz, he, -⟩ := hl'
      have := congrArg Finset.card he
      rw [Finset.card_image_of_injective _ K.perm.injective, hc] at this
      have := Finset.card_le_three (a := x) (b := y) (c := z)
      omega
    · exact ⟨τ, i, rfl⟩
  obtain ⟨f', hf', hfit'⟩ := (show FitsTet _ _ τ' from hl').exists_hasFaces (k := k)
  obtain ⟨o', ho'⟩ := hf'.exists_hasEdges
  have : Nonempty (Label ω k) := by
    obtain ⟨t, ht, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
    obtain ⟨l, -⟩ := K.exists_low_eq (Or.inr h3) (hfit' _ (Finset.image_subset_image ht)
      (by rw [Finset.card_image_of_injective _ K.perm.injective, h3]))
    exact ⟨l⟩
  have hpre : ∀ t : Finset V, ∃ l : Label ω k, t ⊆ s → t.card = 3 →
      Fits R t l ∧ K.low t l = f' (t.image K.perm) := fun t => by
    by_cases ht : t ⊆ s ∧ t.card = 3
    · obtain ⟨l, hl⟩ := K.exists_low_eq (Or.inr ht.2) (hfit' _ (Finset.image_subset_image ht.1)
        (by rw [Finset.card_image_of_injective _ K.perm.injective, ht.2]))
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨Classical.arbitrary _, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ ht⟩
  choose f hf using hpre
  have hedges : ∀ t ⊆ s, t.card = 3 →
      HasEdges (fun e => K.edge e (o' (e.image K.perm))) t (f t) := by
    intro t ht h3
    have hh := ho' _ (Finset.image_subset_image ht)
      (by rw [Finset.card_image_of_injective _ K.perm.injective, h3])
    obtain ⟨hfit, heq⟩ := hf t ht h3
    rw [← heq] at hh
    rcases hft : f t with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩ <;> rw [hft] at hh hfit
    · exact absurd hfit.1 (by omega)
    · exact K.hasEdges_of_low hfit hh
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hfit
      rw [card_four hab hbc hcd] at h3
      omega
  obtain ⟨τ, hτ⟩ := exists_hasFaces hc hedges
  have hpush : HasFaces (Θ.push f) (s.image K.perm) τ' := hf'.congr fun t ht h3 => by
    have hc3 : (t.image K.perm.symm).card = 3 := by
      rw [Finset.card_image_of_injective _ K.perm.symm.injective, h3]
    obtain ⟨hfit, heq⟩ := hf (t.image K.perm.symm)
      (K.image_symm_image s ▸ Finset.image_subset_image ht) hc3
    rw [push, Θ.label_eq_low (Or.inr hc3) hfit, heq, K.image_image_symm]
  have hτfit := hτ.fitsTet fun t ht h3 => (hf t ht h3).1
  obtain rfl := (Θ.hasFaces_push hτ fun t ht h3 => (hf t ht h3).1).unique hpush
  refine ⟨.ofTet τ (Fin.cast (Θ.finrank_state s τ).symm i'), hτfit, ?_⟩
  simp [label]

end TetTwist

end Twist.Pattern

end DouglasReutter.Locality
