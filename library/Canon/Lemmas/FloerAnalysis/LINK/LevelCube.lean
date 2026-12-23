/-
Roofs of graded levelled complexes and the quotients by the images of commuting operators.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
# Quotients of the levels through a roof

Let a family of subgroups `L λ`, indexed by an abelian group, be kept by a differential that
lowers the index by `δ` and let commuting operators `op ω` carry `L (λ + v ω)` into `L λ`; all
groups are killed by two.  Let `φ : C → X` be bijective on the homology of every index, modulo a
family `R` of subgroups of `X`.  If `op ω` is regular modulo `R`, the cone of `op ω` on `C` maps
in the same way to `X` modulo `R` and the image of `op ω`.  Hence two complexes under one roof have
quotients by the images of regular operators with homology of the same size at every index.

Applied to the inclusions of the levels of a filtered complex and to its variables this compares
the pieces of the associated graded complexes modulo variables: on a free complex these operators
are regular, and the roof need not be free.

## Main results

* `FloerAnalysis.Link.IsCyclesIso.cone`: one operator.
* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv`: two complexes under one roof.
-/

namespace FloerAnalysis.Link

variable {I Ω : Type*} [AddCommGroup I]

/-- A levelled complex with operators: the differential lowers the index by `δ`, the operator
`op ω` carries the index `λ + v ω` to `λ`. -/
structure IsOperatorComplex {C : Type*} [AddCommGroup C] (δ : I) (v : Ω → I)
    (L : I → AddSubgroup C) (d : C →+ C) (op : Ω → C →+ C) : Prop where
  /-- The group is killed by two. -/
  add_self : ∀ c : C, c + c = 0
  /-- The differential lowers the index by `δ`. -/
  d_mem : ∀ i c, c ∈ L (i + δ) → d c ∈ L i
  /-- The operators shift the index. -/
  op_mem : ∀ ω i c, c ∈ L (i + v ω) → op ω c ∈ L i
  /-- The operators commute with the differential. -/
  op_d : ∀ ω c, op ω (d c) = d (op ω c)
  /-- The differential squares to zero. -/
  d_d : ∀ c, d (d c) = 0
  /-- The operators commute with one another. -/
  op_comm : ∀ ω ω' c, op ω (op ω' c) = op ω' (op ω c)

/-- The map `φ` from a levelled complex is an isomorphism onto the homology of `X` modulo `R` at
every index, and respects the operators. -/
structure IsCyclesIso {C X : Type*} [AddCommGroup C] [AddCommGroup X] (δ : I) (L : I → AddSubgroup C)
    (d : C →+ C) (op : Ω → C →+ C) (L' R : I → AddSubgroup X) (d' : X →+ X)
    (op' : Ω → X →+ X) (φ : C →+ X) : Prop where
  /-- The map keeps the index. -/
  map_mem : ∀ i c, c ∈ L i → φ c ∈ L' i
  /-- The map commutes with the differentials modulo `R`. -/
  map_d : ∀ i c, c ∈ L (i + δ) → φ (d c) + d' (φ c) ∈ R i
  /-- The map commutes with the operators. -/
  map_op : ∀ ω c, φ (op ω c) = op' ω (φ c)
  /-- A cycle whose image bounds modulo `R` bounds. -/
  inj : ∀ i, ∀ a ∈ L i, d a = 0 → ∀ b ∈ L' (i + δ), φ a + d' b ∈ R i →
    ∃ a' ∈ L (i + δ), d a' = a
  /-- Every cycle modulo `R` is the image of a cycle, up to boundaries. -/
  surj : ∀ i, ∀ b ∈ L' (i + δ), d' b ∈ R i → ∃ a ∈ L (i + δ), d a = 0 ∧
    ∃ b' ∈ L' (i + δ + δ), φ a + b + d' b' ∈ R (i + δ)

/-- The subgroups spanned by the images of the operators of a list. -/
def modPart {X : Type*} [AddCommGroup X] (v : Ω → I) (L : I → AddSubgroup X)
    (op : Ω → X →+ X) : List Ω → I → AddSubgroup X
  | [], _ => ⊥
  | ω :: l, i => modPart v L op l i ⊔ (L (i + v ω)).map (op ω)

section Cone

variable {C X : Type*} [AddCommGroup C] [AddCommGroup X] {δ : I} {v : Ω → I}
  {L : I → AddSubgroup C} {d : C →+ C} {op : Ω → C →+ C} {L' R : I → AddSubgroup X}
  {d' : X →+ X} {op' : Ω → X →+ X} {φ : C →+ X} (ω : Ω)

/-- The levels of the cone of the operator `op ω`. -/
def coneLevel (δ : I) (v : Ω → I) (L : I → AddSubgroup C) (ω : Ω) (i : I) :
    AddSubgroup (C × C) :=
  (L i).prod (L (i + v ω - δ))

/-- The differential `(a, b) ↦ (d a + op b, d b)` of the cone. -/
def coneMap (d : C →+ C) (op : Ω → C →+ C) (ω : Ω) : C × C →+ C × C :=
  (d.comp (AddMonoidHom.fst C C) + (op ω).comp (AddMonoidHom.snd C C)).prod
    (d.comp (AddMonoidHom.snd C C))

/-- The operators of the cone. -/
def coneOp (op : Ω → C →+ C) (ω' : Ω) : C × C →+ C × C :=
  (op ω').prodMap (op ω')

/-- The differential of the cone, in coordinates. -/
theorem coneMap_apply (a b : C) : coneMap d op ω (a, b) = (d a + op ω b, d b) := rfl

/-- The cone is a complex with operators. -/
theorem IsOperatorComplex.cone (h : IsOperatorComplex δ v L d op) :
    IsOperatorComplex δ v (coneLevel δ v L ω) (coneMap d op ω) (coneOp op) where
  add_self c := Prod.ext (h.add_self _) (h.add_self _)
  d_mem i c hc := by
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hc
    refine AddSubgroup.mem_prod.2 ⟨add_mem (h.d_mem i _ h1) (h.op_mem ω i _ ?_),
      h.d_mem _ _ ?_⟩
    · rwa [show i + δ + v ω - δ = i + v ω by abel] at h2
    · rwa [show i + δ + v ω - δ = i + v ω - δ + δ by abel] at h2
  op_mem ω' i c hc := by
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hc
    refine AddSubgroup.mem_prod.2 ⟨h.op_mem ω' i _ h1, h.op_mem ω' _ _ ?_⟩
    rwa [show i + v ω' + v ω - δ = i + v ω - δ + v ω' by abel] at h2
  op_d ω' c := Prod.ext
    (by simp [coneMap, coneOp, h.op_d, h.op_comm ω' ω]) (by simp [coneMap, coneOp, h.op_d])
  d_d c := Prod.ext
    (by simp [coneMap, h.d_d, h.op_d, h.add_self]) (by simp [coneMap, h.d_d])
  op_comm ω₁ ω₂ c := Prod.ext (h.op_comm _ _ _) (h.op_comm _ _ _)

/-- **One operator.**  If `op ω` is regular modulo `R`, the cone maps isomorphically onto the
homology modulo `R` and its image. -/
theorem IsCyclesIso.cone (hC : IsOperatorComplex δ v L d op)
    (hX : IsOperatorComplex δ v L' d' op') (h : IsCyclesIso δ L d op L' R d' op' φ)
    (hR : ∀ i c, c ∈ R (i + δ) → d' c ∈ R i)
    (hRop : ∀ ω' i c, c ∈ R (i + v ω') → op' ω' c ∈ R i)
    (hreg : ∀ i c, c ∈ L' (i + v ω) → op' ω c ∈ R i → c ∈ R (i + v ω)) :
    IsCyclesIso δ (coneLevel δ v L ω) (coneMap d op ω) (coneOp op) L'
      (fun i => R i ⊔ (L' (i + v ω)).map (op' ω)) d' op' (φ.comp (AddMonoidHom.fst C C)) := by
  have hswap : ∀ {x y z : X}, x + y = z → x + z = y := fun {x y z} e => by
    rw [← e, ← add_assoc, hX.add_self, zero_add]
  have hdd : ∀ c, d' (d' c) = 0 := hX.d_d
  refine ⟨fun i c hc => h.map_mem i _ (AddSubgroup.mem_prod.1 hc).1, fun i c hc => ?_,
    fun ω' c => h.map_op ω' _, fun i a ha hda b hb hab => ?_, fun i b hb hdb => ?_⟩
  · obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hc
    rw [show i + δ + v ω - δ = i + v ω by abel] at h2
    change φ (d c.1 + op ω c.2) + d' (φ c.1) ∈ _
    rw [map_add, h.map_op, add_right_comm]
    exact AddSubgroup.mem_sup.2 ⟨_, h.map_d i _ h1, _, ⟨_, h.map_mem _ _ h2, rfl⟩, rfl⟩
  · obtain ⟨a₀, a₁⟩ := a
    obtain ⟨ha₀, ha₁⟩ := AddSubgroup.mem_prod.1 ha
    change a₀ ∈ L i at ha₀
    change a₁ ∈ L (i + v ω - δ) at ha₁
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hda
    change d a₀ + op ω a₁ = 0 at h0
    change d a₁ = 0 at h1
    change φ a₀ + d' b ∈ _ at hab
    obtain ⟨r, hr, _, ⟨c, hc, rfl⟩, hrc⟩ := AddSubgroup.mem_sup.1 hab
    have hda₀ : d a₀ = op ω a₁ := by
      rw [eq_neg_of_add_eq_zero_left h0, neg_eq_iff_add_eq_zero, hC.add_self]
    have hc' : c ∈ L' (i + v ω - δ + δ) := by rwa [sub_add_cancel]
    -- the second coordinate bounds
    have hmem : φ a₁ + d' c ∈ R (i + v ω - δ) := by
      have e : i + v ω - δ = i - δ + v ω := by abel
      rw [e]
      refine hreg _ _ ?_ ?_
      · rw [← e]
        exact add_mem (h.map_mem _ _ ha₁) (hX.d_mem _ _ hc')
      · have hd : op' ω (d' c) = d' r + d' (φ a₀) := by
          have := congrArg d' hrc
          rw [map_add, map_add, hdd, add_zero, ← hX.op_d] at this
          exact (hswap this).symm
        rw [map_add, ← h.map_op, ← hda₀, hd, add_comm (d' r), ← add_assoc]
        exact add_mem (h.map_d _ _ (by rwa [sub_add_cancel])) (hR _ _ (by rwa [sub_add_cancel]))
    obtain ⟨g₁, hg₁, rfl⟩ := h.inj _ a₁ ha₁ h1 c hc' hmem
    -- the cycle to correct it by
    rw [sub_add_cancel] at hg₁
    obtain ⟨h₁, hh₁, hdh₁, e, he, hmem'⟩ := h.surj (i + v ω - δ) (φ g₁ + c)
      (by rw [sub_add_cancel]; exact add_mem (h.map_mem _ _ hg₁) hc) (by
        rw [map_add]
        have := add_mem (h.map_d (i + v ω - δ) g₁ (by rwa [sub_add_cancel])) hmem
        rwa [show φ (d g₁) + d' (φ g₁) + (φ (d g₁) + d' c) =
          (φ (d g₁) + φ (d g₁)) + (d' (φ g₁) + d' c) by abel, hX.add_self, zero_add] at this)
    rw [sub_add_cancel] at hh₁ hmem' he
    have he' : e ∈ L' (i + δ + v ω) := by
      rwa [show i + δ + v ω = i + v ω + δ by abel]
    obtain ⟨g₀, hg₀, hdg₀⟩ := h.inj i (a₀ + op ω (g₁ + h₁))
      (add_mem ha₀ (hC.op_mem ω i _ (add_mem hg₁ hh₁)))
      (by rw [map_add, hda₀, ← hC.op_d, map_add, hdh₁, add_zero, hC.add_self])
      (b + op' ω e) (add_mem hb (hX.op_mem ω _ _ he')) (by
        rw [map_add φ, h.map_op, map_add φ g₁, map_add d' b, ← hX.op_d]
        rw [show φ a₀ + op' ω (φ g₁ + φ h₁) + (d' b + op' ω (d' e)) =
          (φ a₀ + d' b) + (op' ω (φ g₁ + φ h₁) + op' ω (d' e)) by abel, ← hrc, ← map_add,
          add_assoc, ← map_add,
          show c + (φ g₁ + φ h₁ + d' e) = φ h₁ + (φ g₁ + c) + d' e by abel]
        exact add_mem hr (hRop ω i _ hmem'))
    refine ⟨(g₀, g₁ + h₁), AddSubgroup.mem_prod.2 ⟨hg₀, ?_⟩, Prod.ext ?_ ?_⟩
    · rw [show i + δ + v ω - δ = i + v ω by abel]
      exact add_mem hg₁ hh₁
    · change d g₀ + op ω (g₁ + h₁) = a₀
      rw [hdg₀, add_assoc, hC.add_self, add_zero]
    · change d (g₁ + h₁) = d g₁
      rw [map_add, hdh₁, add_zero]
  · obtain ⟨r, hr, _, ⟨c, hc, rfl⟩, hrc⟩ := AddSubgroup.mem_sup.1 hdb
    have hdc : d' c ∈ R (i - δ + v ω) := by
      refine hreg _ _ (hX.d_mem _ _ ?_) ?_
      · rwa [show i - δ + v ω + δ = i + v ω by abel]
      · have := congrArg d' hrc
        rw [map_add, hdd, ← hX.op_d] at this
        rw [eq_neg_of_add_eq_zero_right this]
        exact neg_mem (hR _ _ (by rwa [sub_add_cancel]))
    obtain ⟨f₁, hf₁, hdf₁, e, he, hmem⟩ := h.surj (i + v ω - δ) c
      (by rwa [sub_add_cancel]) (by rwa [show i + v ω - δ = i - δ + v ω by abel])
    rw [sub_add_cancel] at hf₁ hmem he
    have he' : e ∈ L' (i + δ + v ω) := by
      rwa [show i + δ + v ω = i + v ω + δ by abel]
    obtain ⟨g₀, hg₀, hdg₀⟩ := h.inj i (op ω f₁) (hC.op_mem _ _ _ hf₁)
      (by rw [← hC.op_d, hdf₁, map_zero])
      (b + op' ω e) (add_mem hb (hX.op_mem _ _ _ he')) (by
        rw [map_add, h.map_op, ← hX.op_d, ← hrc,
          show op' ω (φ f₁) + (r + op' ω c + op' ω (d' e)) =
            r + (op' ω (φ f₁) + op' ω c + op' ω (d' e)) by abel, ← map_add, ← map_add]
        exact add_mem hr (hRop ω i _ hmem))
    have hmem₀ : d' (φ g₀ + (b + op' ω e)) ∈ R i := by
      rw [map_add]
      have h2 : φ (d g₀) + d' (b + op' ω e) ∈ R i := by
        rw [hdg₀, h.map_op, map_add, ← hX.op_d, ← hrc,
          show op' ω (φ f₁) + (r + op' ω c + op' ω (d' e)) =
            r + (op' ω (φ f₁) + op' ω c + op' ω (d' e)) by abel, ← map_add, ← map_add]
        exact add_mem hr (hRop ω i _ hmem)
      have := add_mem (h.map_d i g₀ hg₀) h2
      rwa [show φ (d g₀) + d' (φ g₀) + (φ (d g₀) + d' (b + op' ω e)) =
        (φ (d g₀) + φ (d g₀)) + (d' (φ g₀) + d' (b + op' ω e)) by abel,
        hX.add_self, zero_add] at this
    obtain ⟨h₀, hh₀, hdh₀, e₀, he₀, hmem₁⟩ := h.surj i (φ g₀ + (b + op' ω e))
      (add_mem (h.map_mem _ _ hg₀) (add_mem hb (hX.op_mem _ _ _ he'))) hmem₀
    refine ⟨(g₀ + h₀, f₁), AddSubgroup.mem_prod.2 ⟨add_mem hg₀ hh₀, ?_⟩, Prod.ext ?_ hdf₁,
      e₀, he₀, AddSubgroup.mem_sup.2 ⟨_, hmem₁, _, ⟨e, he', rfl⟩, ?_⟩⟩
    · rwa [show i + δ + v ω - δ = i + v ω by abel]
    · change d (g₀ + h₀) + op ω f₁ = 0
      rw [map_add, hdh₀, add_zero, hdg₀, hC.add_self]
    · change _ = φ (g₀ + h₀) + b + d' e₀
      rw [map_add, show φ h₀ + (φ g₀ + (b + op' ω e)) + d' e₀ + op' ω e =
        (φ g₀ + φ h₀ + b + d' e₀) + (op' ω e + op' ω e) by abel, hX.add_self, add_zero]

end Cone

section Roof

universe u

variable {δ : I} {v : Ω → I} {X : Type*} [AddCommGroup X] {L' : I → AddSubgroup X}
  {d' : X →+ X} {op' : Ω → X →+ X}

/-- Each operator of the list is regular modulo those after it. -/
def IsRegularList (v : Ω → I) (L : I → AddSubgroup X) (op : Ω → X →+ X) : List Ω → Prop
  | [] => True
  | ω :: l => IsRegularList v L op l ∧
      ∀ i c, c ∈ L (i + v ω) → op ω c ∈ modPart v L op l i → c ∈ modPart v L op l (i + v ω)

/-- The differential keeps the images of the operators. -/
theorem IsOperatorComplex.d_mem_modPart (h : IsOperatorComplex δ v L' d' op') :
    ∀ (l : List Ω) (i : I) (c : X), c ∈ modPart v L' op' l (i + δ) → d' c ∈ modPart v L' op' l i
  | [], i, c, hc => by
    rw [modPart, AddSubgroup.mem_bot] at hc ⊢
    rw [hc, map_zero]
  | ω :: l, i, c, hc => by
    obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hc
    rw [map_add, ← h.op_d]
    refine AddSubgroup.mem_sup.2
      ⟨_, h.d_mem_modPart l i r hr, _, ⟨_, h.d_mem _ _ ?_, rfl⟩, rfl⟩
    rwa [show i + v ω + δ = i + δ + v ω by abel]

/-- The operators keep the images of the operators. -/
theorem IsOperatorComplex.op_mem_modPart (h : IsOperatorComplex δ v L' d' op') :
    ∀ (l : List Ω) (ω' : Ω) (i : I) (c : X),
      c ∈ modPart v L' op' l (i + v ω') → op' ω' c ∈ modPart v L' op' l i
  | [], ω', i, c, hc => by
    rw [modPart, AddSubgroup.mem_bot] at hc ⊢
    rw [hc, map_zero]
  | ω :: l, ω', i, c, hc => by
    obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hc
    rw [map_add, h.op_comm ω' ω]
    refine AddSubgroup.mem_sup.2
      ⟨_, h.op_mem_modPart l ω' i r hr, _, ⟨_, h.op_mem ω' _ _ ?_, rfl⟩, rfl⟩
    rwa [show i + v ω + v ω' = i + v ω' + v ω by abel]

variable {Y : Type*} [AddCommGroup Y] {L'' : I → AddSubgroup Y} {d'' : Y →+ Y}
  {op'' : Ω → Y →+ Y} {C : Type u} [AddCommGroup C] {L : I → AddSubgroup C} {d : C →+ C}
  {op : Ω → C →+ C} {φ : C →+ X} {ψ : C →+ Y}

/-- The roof of two complexes gives a roof of their quotients by a list of regular operators. -/
theorem exists_roof_modPart (hC : IsOperatorComplex δ v L d op)
    (hX : IsOperatorComplex δ v L' d' op') (hY : IsOperatorComplex δ v L'' d'' op'')
    (hφ : IsCyclesIso δ L d op L' ⊥ d' op' φ) (hψ : IsCyclesIso δ L d op L'' ⊥ d'' op'' ψ) :
    ∀ l : List Ω, IsRegularList v L' op' l → IsRegularList v L'' op'' l →
      ∃ (C' : Type u) (_ : AddCommGroup C') (L₁ : I → AddSubgroup C') (d₁ : C' →+ C')
        (op₁ : Ω → C' →+ C') (φ₁ : C' →+ X) (ψ₁ : C' →+ Y),
        IsOperatorComplex δ v L₁ d₁ op₁ ∧
        IsCyclesIso δ L₁ d₁ op₁ L' (modPart v L' op' l) d' op' φ₁ ∧
        IsCyclesIso δ L₁ d₁ op₁ L'' (modPart v L'' op'' l) d'' op'' ψ₁
  | [], _, _ => ⟨C, inferInstance, L, d, op, φ, ψ, hC, hφ, hψ⟩
  | ω :: l, hl, hl' => by
    obtain ⟨C', _, L₁, d₁, op₁, φ₁, ψ₁, h₁, h₂, h₃⟩ :=
      exists_roof_modPart hC hX hY hφ hψ l hl.1 hl'.1
    exact ⟨C' × C', inferInstance, _, _, _, _, _, h₁.cone ω,
      h₂.cone ω h₁ hX (hX.d_mem_modPart l) (hX.op_mem_modPart l) hl.2,
      h₃.cone ω h₁ hY (hY.d_mem_modPart l) (hY.op_mem_modPart l) hl'.2⟩

/-- The homology at the index `i` of the levels modulo `R`. -/
abbrev quotientHomology (δ : I) (L R : I → AddSubgroup X) (d : X →+ X) (i : I) : Type _ :=
  ↥(L i ⊓ (R (i - δ)).comap d) ⧸
    (R i ⊔ (L (i + δ)).map d).addSubgroupOf (L i ⊓ (R (i - δ)).comap d)

/-- The map from the cycles of the roof onto the homology modulo `R`, whose kernel is the
boundaries. -/
theorem IsCyclesIso.exists_surjective {R : I → AddSubgroup X}
    (hX : IsOperatorComplex δ v L' d' op') (h : IsCyclesIso δ L d op L' R d' op' φ) (i : I) :
    ∃ f : ↥(L i ⊓ d.ker) →+ quotientHomology δ L' R d' i,
      Function.Surjective f ∧ f.ker = ((L (i + δ)).map d).addSubgroupOf (L i ⊓ d.ker) := by
  have hcyc : ∀ a ∈ L i ⊓ d.ker, φ a ∈ L' i ⊓ (R (i - δ)).comap d' := fun a ha => by
    refine ⟨h.map_mem _ _ ha.1, ?_⟩
    have := h.map_d (i - δ) a (by rw [sub_add_cancel]; exact ha.1)
    rwa [show d a = 0 from ha.2, map_zero, zero_add] at this
  let f : ↥(L i ⊓ d.ker) →+ quotientHomology δ L' R d' i :=
    (QuotientAddGroup.mk' _).comp ((φ.comp (L i ⊓ d.ker).subtype).codRestrict _
      fun a => hcyc a.1 a.2)
  refine ⟨f, fun q => ?_, ?_⟩
  · obtain ⟨⟨b, hb, hdb⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hb' : b ∈ L' (i - δ + δ) := by rwa [sub_add_cancel]
    obtain ⟨a, ha, hda, b', hb'', hmem⟩ := h.surj (i - δ) b hb' hdb
    rw [sub_add_cancel] at ha hmem hb''
    refine ⟨⟨a, ha, hda⟩, (QuotientAddGroup.eq_iff_sub_mem).2 ?_⟩
    change φ a - b ∈ R i ⊔ (L' (i + δ)).map d'
    refine AddSubgroup.mem_sup.2 ⟨_, hmem, _, neg_mem ⟨b', hb'', rfl⟩, ?_⟩
    rw [sub_eq_add_neg, show -b = b from neg_eq_iff_add_eq_zero.2 (hX.add_self b)]
    abel
  · ext ⟨a, ha⟩
    refine (QuotientAddGroup.eq_zero_iff _).trans ?_
    change φ a ∈ R i ⊔ (L' (i + δ)).map d' ↔ a ∈ (L (i + δ)).map d
    constructor
    · intro hmem
      obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, hrb⟩ := AddSubgroup.mem_sup.1 hmem
      exact h.inj i a ha.1 ha.2 b hb (by rwa [← hrb, add_assoc, hX.add_self, add_zero])
    · rintro ⟨c, hc, rfl⟩
      refine AddSubgroup.mem_sup.2
        ⟨_, h.map_d i c hc, _, ⟨φ c, h.map_mem _ _ hc, rfl⟩, ?_⟩
      rw [add_assoc, hX.add_self, add_zero]

/-- **Two complexes under one roof** have quotients by regular operators with isomorphic
homology at every index. -/
theorem nonempty_quotientHomology_addEquiv (hC : IsOperatorComplex δ v L d op)
    (hX : IsOperatorComplex δ v L' d' op') (hY : IsOperatorComplex δ v L'' d'' op'')
    (hφ : IsCyclesIso δ L d op L' ⊥ d' op' φ) (hψ : IsCyclesIso δ L d op L'' ⊥ d'' op'' ψ)
    (l : List Ω) (hl : IsRegularList v L' op' l) (hl' : IsRegularList v L'' op'' l) (i : I) :
    Nonempty (quotientHomology δ L' (modPart v L' op' l) d' i ≃+
      quotientHomology δ L'' (modPart v L'' op'' l) d'' i) := by
  obtain ⟨C', _, L₁, d₁, op₁, φ₁, ψ₁, h₁, h₂, h₃⟩ := exists_roof_modPart hC hX hY hφ hψ l hl hl'
  obtain ⟨f, hf, hfk⟩ := h₂.exists_surjective hX i
  obtain ⟨g, hg, hgk⟩ := h₃.exists_surjective hY i
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (hfk.trans hgk.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))⟩

end Roof

end FloerAnalysis.Link
