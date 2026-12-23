import Canon.Lemmas.ComplementaryLemmas.ThetaSets.SegalSquares

/-!
# The structure of Segal coverings of shapes

A Segal covering of a shape `[m](θ₁, …, θ_m)` of `Θ_{n+1}` is an inert pushout square. Its bases
are two intervals that cover `[m]` and meet in the base of the fourth shape. Over an edge of `[m]`
that lies in both intervals, the labels form a Segal covering of `Θ_n`. Over an edge that lies in
only one of them, the map of labels is an isomorphism. It follows that a Segal covering is also a
pullback square.
-/

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Theta

variable {n : ℕ}

section Edges

variable {R S T : Theta (n + 1)}

/-- An edge of the base `[m]` of a shape, as the surjective map `[m] → [1]` that passes it. -/
abbrev Edge (T : Theta (n + 1)) : Type :=
  {g : T.toWreath.base.unop ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom}

/-- The label of a shape at an edge. -/
abbrev label (T : Theta (n + 1)) (e : Edge T) : Theta n :=
  op (T.toWreath.fiber ⟨some e, Option.some_ne_none e⟩)

/-- The map that a map of shapes gives on the bases. -/
abbrev baseMap (f : S ⟶ T) : S.toWreath.base.unop ⟶ T.toWreath.base.unop :=
  (toWreathHom f).base.unop

theorem passes_iff (φ : S.toWreath.base.unop ⟶ T.toWreath.base.unop) (d : Edge S) (e : Edge T) :
    (SimplexCategory.intervalModBoundary.map φ.op).hom.toFun (some e) = some d ↔
      φ ≫ e.1 = d.1 := by
  change (if h : Function.Surjective (φ ≫ e.1).toOrderHom then some (⟨_, h⟩ : Edge S)
    else none) = some d ↔ _
  split_ifs with hs
  · exact (Option.some_injective _).eq_iff.trans Subtype.ext_iff
  · refine ⟨False.elim, fun h => absurd ?_ hs⟩
    rw [h]
    exact d.2

/-- A map to `[1]` passes an edge if a restriction of it does. -/
theorem surjective_of_comp_eq {φ : S.toWreath.base.unop ⟶ T.toWreath.base.unop}
    {g : T.toWreath.base.unop ⟶ ⦋1⦌} {d : Edge S} (h : φ ≫ g = d.1) :
    Function.Surjective g.toOrderHom := by
  have := d.2
  rw [← h] at this
  exact Function.Surjective.of_comp (g := φ.toOrderHom) this

/-- The map of labels over an edge `d` of `S` and the edge `e` of `T` in which it lies. -/
def labelMap (f : S ⟶ T) {d : Edge S} {e : Edge T} (h : baseMap f ≫ e.1 = d.1) :
    label S d ⟶ label T e :=
  ((toWreathHom f).fiber ⟨some e, Option.some_ne_none e⟩ ⟨some d, Option.some_ne_none d⟩
    ((passes_iff (baseMap f) d e).2 h)).op

theorem labelMap_comp (f : R ⟶ S) (g : S ⟶ T) {c : Edge R} {d : Edge S} {e : Edge T}
    (h : baseMap f ≫ d.1 = c.1) (h' : baseMap g ≫ e.1 = d.1)
    (h'' : baseMap (f ≫ g) ≫ e.1 = c.1) :
    labelMap (f ≫ g) h'' = labelMap f h ≫ labelMap g h' :=
  congrArg Quiver.Hom.op (ComplementaryLemmas.ThetaSets.fiber_comp f g _ _ _)

theorem inert_labelMap {f : S ⟶ T} (hf : inert (n + 1) f) {d : Edge S} {e : Edge T}
    (h : baseMap f ≫ e.1 = d.1) : inert n (labelMap f h) :=
  hf.2 _ _ _

theorem labelMap_congr {f g : S ⟶ T} (hfg : f = g) {d : Edge S} {e : Edge T}
    (h : baseMap f ≫ e.1 = d.1) : labelMap f h = labelMap g (hfg ▸ h) := by
  subst hfg
  rfl

/-- A map of shapes is determined by the maps of bases and of labels. -/
theorem hom_ext_labels {f g : S ⟶ T} (hb : baseMap f = baseMap g)
    (hl : ∀ (d : Edge S) (e : Edge T) (h : baseMap f ≫ e.1 = d.1) (h' : baseMap g ≫ e.1 = d.1),
      labelMap f h = labelMap g h') : f = g := by
  refine Quiver.Hom.unop_inj (Wreath.Hom.ext' (Quiver.Hom.unop_inj hb) ?_)
  rintro ⟨_ | e, he⟩ ⟨_ | d, hd⟩ h h'
  · exact absurd rfl he
  · exact absurd rfl he
  · exact absurd rfl hd
  · exact Quiver.Hom.op_inj
      (hl d e ((passes_iff (baseMap f) d e).1 h) ((passes_iff (baseMap g) d e).1 h'))

/-- A map of bases and maps of labels over the edges that it passes form a map of shapes. -/
theorem exists_hom_of_labels (φ : S.toWreath.base.unop ⟶ T.toWreath.base.unop)
    (v : ∀ (d : Edge S) (e : Edge T), φ ≫ e.1 = d.1 → (label S d ⟶ label T e)) :
    ∃ f : S ⟶ T, baseMap f = φ ∧
      ∀ (d : Edge S) (e : Edge T) (h : baseMap f ≫ e.1 = d.1) (h' : φ ≫ e.1 = d.1),
        labelMap f h = v d e h' :=
  ⟨Quiver.Hom.op ⟨φ.op, fun
    | ⟨some e, _⟩, ⟨some d, _⟩, h => (v d e ((passes_iff φ d e).1 h)).unop
    | ⟨none, hi⟩, _, _ => absurd rfl hi
    | _, ⟨none, hj⟩, _ => absurd rfl hj⟩, rfl, fun _ _ _ _ => rfl⟩

end Edges

section Suspend

variable {S T : Theta (n + 1)} {V : Theta n}

variable (V) in
/-- The only edge of a suspension. -/
abbrev suspendEdge : Edge ((suspend n).obj V) :=
  ⟨𝟙 _, Function.surjective_id⟩

/-- An edge of `[1]` is the identity. -/
theorem eq_suspendEdge (e : Edge ((suspend n).obj V)) : e = suspendEdge V := by
  obtain ⟨(e : ⦋1⦌ ⟶ ⦋1⦌), he⟩ := e
  have : Epi e := SimplexCategory.epi_iff_surjective.2 he
  exact Subtype.ext (SimplexCategory.eq_id_of_epi e)

theorem passes_suspend {g : T.toWreath.base.unop ⟶ ⦋1⦌}
    {i : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase}
    {j : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase}
    (h : (SimplexCategory.intervalModBoundary.map g.op).hom.toFun i.1 = j.1) :
    ∃ hg : Function.Surjective g.toOrderHom, ⟨some ⟨g, hg⟩, Option.some_ne_none _⟩ = j := by
  obtain ⟨_ | i, hi⟩ := i
  · exact absurd rfl hi
  obtain rfl := eq_suspendEdge (V := cell n 0 n.zero_le) i
  change (if h : Function.Surjective (g ≫ 𝟙 _).toOrderHom then some (⟨_, h⟩ : Edge T)
    else none) = j.1 at h
  rw [Category.comp_id] at h
  split_ifs at h with hs
  · exact ⟨hs, Subtype.ext h⟩
  · exact absurd h.symm j.2

/-- The map to a suspension with given maps on the base and, if that passes an edge, on the label
there. -/
def toSuspend (g : T.toWreath.base.unop ⟶ ⦋1⦌)
    (u : ∀ hg : Function.Surjective g.toOrderHom, label T ⟨g, hg⟩ ⟶ V) :
    T ⟶ (suspend n).obj V :=
  Quiver.Hom.op ⟨g.op, fun _ _ h =>
    (u (passes_suspend h).fst).unop ≫ eqToHom (congrArg T.toWreath.fiber (passes_suspend h).snd)⟩

theorem baseMap_toSuspend (g : T.toWreath.base.unop ⟶ ⦋1⦌)
    (u : ∀ hg : Function.Surjective g.toOrderHom, label T ⟨g, hg⟩ ⟶ V) :
    baseMap (toSuspend g u) ≫ (suspendEdge V).1 = g :=
  Category.comp_id _

theorem labelMap_toSuspend (g : T.toWreath.base.unop ⟶ ⦋1⦌)
    (u : ∀ hg : Function.Surjective g.toOrderHom, label T ⟨g, hg⟩ ⟶ V)
    (hg : Function.Surjective g.toOrderHom) :
    labelMap (toSuspend g u) (d := ⟨g, hg⟩) (baseMap_toSuspend g u) = u hg :=
  Quiver.Hom.unop_inj (Category.comp_id _)

/-- A map to a suspension is determined by the maps on the base and on the label. -/
theorem suspend_hom_ext {f g : T ⟶ (suspend n).obj V} (hb : baseMap f = baseMap g)
    (hl : ∀ (d : Edge T) (h : baseMap f ≫ (suspendEdge V).1 = d.1)
      (h' : baseMap g ≫ (suspendEdge V).1 = d.1), labelMap f h = labelMap g h') : f = g := by
  refine hom_ext_labels hb fun d e h h' => ?_
  obtain rfl := eq_suspendEdge e
  exact hl d h h'

theorem labelMap_comp_toSuspend (f : S ⟶ T) {g : T.toWreath.base.unop ⟶ ⦋1⦌}
    {u : ∀ hg : Function.Surjective g.toOrderHom, label T ⟨g, hg⟩ ⟶ V} {d : Edge S}
    (hg : Function.Surjective g.toOrderHom) (h' : baseMap f ≫ g = d.1)
    (h : baseMap (f ≫ toSuspend g u) ≫ (suspendEdge V).1 = d.1) :
    labelMap (f ≫ toSuspend g u) h = labelMap f (e := ⟨g, hg⟩) h' ≫ u hg := by
  rw [labelMap_comp f (toSuspend g u) (d := ⟨g, hg⟩) h' (baseMap_toSuspend g u),
    labelMap_toSuspend]
  rfl

end Suspend

section Pushout

variable {X₁ X₂ X₃ X₄ : Theta (n + 1)} {f₁₂ : X₁ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₂₄ : X₂ ⟶ X₄}
  {f₃₄ : X₃ ⟶ X₄}

open ComplementaryLemmas.ThetaSets (toChain toChain_ext)

/-- Maps out of the base of a pushout are determined by their restrictions. -/
theorem base_hom_ext (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) {g g' : X₄.toWreath.base.unop ⟶ ⦋1⦌}
    (h₂ : baseMap f₂₄ ≫ g = baseMap f₂₄ ≫ g') (h₃ : baseMap f₃₄ ≫ g = baseMap f₃₄ ≫ g') :
    g = g' := by
  have : toChain X₄ g = toChain X₄ g' :=
    hP.hom_ext (toChain_ext (congrArg Quiver.Hom.op h₂)) (toChain_ext (congrArg Quiver.Hom.op h₃))
  exact congrArg baseMap this

/-- Maps out of the bases of a pushout square can be glued. -/
theorem exists_baseMap_comp_eq (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄)
    (g₂ : X₂.toWreath.base.unop ⟶ ⦋1⦌) (g₃ : X₃.toWreath.base.unop ⟶ ⦋1⦌)
    (w : baseMap f₁₂ ≫ g₂ = baseMap f₁₃ ≫ g₃) :
    ∃ g : X₄.toWreath.base.unop ⟶ ⦋1⦌, baseMap f₂₄ ≫ g = g₂ ∧ baseMap f₃₄ ≫ g = g₃ := by
  have w' : f₁₂ ≫ toChain X₂ g₂ = f₁₃ ≫ toChain X₃ g₃ := toChain_ext (congrArg Quiver.Hom.op w)
  exact ⟨baseMap (hP.desc _ _ w'), congrArg baseMap (hP.inl_desc _ _ w'),
    congrArg baseMap (hP.inr_desc _ _ w')⟩

/-- The map to `[1]` that is `1` from the vertex number `k` on. -/
def step (m : SimplexCategory) (k : ℕ) : m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun x => if k ≤ x.val then 1 else 0, fun x y (hxy : x.val ≤ y.val) => by
      change (if k ≤ x.val then (1 : Fin 2) else 0) ≤ if k ≤ y.val then 1 else 0
      split_ifs
      exacts [le_rfl, absurd (by omega) ‹¬ k ≤ y.val›, Fin.zero_le _, le_rfl]⟩

theorem step_apply (m : SimplexCategory) (k : ℕ) (x : Fin (m.len + 1)) :
    (step m k).toOrderHom x = if k ≤ x.val then 1 else 0 :=
  rfl

/-- The vertices of a pushout come from its two sides. -/
theorem vertex_cover (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄)
    (v : Fin (X₄.toWreath.base.unop.len + 1)) :
    (∃ a, (baseMap f₂₄).toOrderHom a = v) ∨ ∃ b, (baseMap f₃₄).toOrderHom b = v := by
  by_contra hv
  have key : ∀ x, x ≠ v → (step X₄.toWreath.base.unop v).toOrderHom x =
      (step X₄.toWreath.base.unop (v + 1)).toOrderHom x := fun x hx => by
    have : x.val ≠ v.val := fun h => hx (Fin.ext h)
    rw [step_apply, step_apply]
    split_ifs <;> first | rfl | omega
  have e := base_hom_ext hP (g := step _ v) (g' := step _ (v + 1))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
      key _ fun h => hv (Or.inl ⟨a, h⟩))))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun b =>
      key _ fun h => hv (Or.inr ⟨b, h⟩))))
  have h := congrArg (fun φ => φ.toOrderHom v) e
  dsimp only at h
  rw [step_apply, step_apply, if_pos le_rfl, if_neg (by omega)] at h
  exact absurd h (by decide)

/-- A vertex of a pushout that comes from both sides comes from their common part. -/
theorem exists_vertex_of_eq (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄)
    {a : Fin (X₂.toWreath.base.unop.len + 1)} {b : Fin (X₃.toWreath.base.unop.len + 1)}
    (hab : (baseMap f₂₄).toOrderHom a = (baseMap f₃₄).toOrderHom b) :
    ∃ c, (baseMap f₂₄).toOrderHom ((baseMap f₁₂).toOrderHom c) = (baseMap f₂₄).toOrderHom a := by
  by_contra hc
  set v := (baseMap f₂₄).toOrderHom a
  have w : baseMap f₁₂ ≫ baseMap f₂₄ = baseMap f₁₃ ≫ baseMap f₃₄ := congrArg baseMap hP.w
  obtain ⟨g, h₂, h₃⟩ := exists_baseMap_comp_eq hP (baseMap f₂₄ ≫ step _ v)
    (baseMap f₃₄ ≫ step _ (v + 1)) (by
      rw [← Category.assoc, ← Category.assoc, ← w]
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
      have : ((baseMap f₂₄).toOrderHom ((baseMap f₁₂).toOrderHom c)).val ≠ v.val :=
        fun h => hc ⟨c, Fin.ext h⟩
      change (step _ v).toOrderHom ((baseMap f₂₄).toOrderHom ((baseMap f₁₂).toOrderHom c)) =
        (step _ (v + 1)).toOrderHom ((baseMap f₂₄).toOrderHom ((baseMap f₁₂).toOrderHom c))
      rw [step_apply, step_apply]
      split_ifs <;> first | rfl | omega)
  have e₂ : g.toOrderHom v = (step _ v).toOrderHom v := congrArg (fun φ => φ.toOrderHom a) h₂
  have e₃ : g.toOrderHom ((baseMap f₃₄).toOrderHom b) = (step _ (v + 1)).toOrderHom
    ((baseMap f₃₄).toOrderHom b) := congrArg (fun φ => φ.toOrderHom b) h₃
  rw [← hab, e₂, step_apply, step_apply, if_pos le_rfl, if_neg (by omega)] at e₃
  exact absurd e₃ (by decide)

/-- A map to `[1]` that passes no edge is constant. -/
theorem eq_const_of_not_surjective {m : SimplexCategory} {g : m ⟶ ⦋1⦌}
    (hg : ¬ Function.Surjective g.toOrderHom) (x y : Fin (m.len + 1)) :
    g.toOrderHom x = g.toOrderHom y := by
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  by_contra h
  refine hg fun i => ?_
  obtain hx | hx := key (g.toOrderHom x) <;> obtain hy | hy := key (g.toOrderHom y) <;>
    obtain rfl | rfl := key i
  all_goals first
    | exact absurd (hx.trans hy.symm) h
    | exact ⟨x, hx⟩
    | exact ⟨y, hy⟩

/-- An edge of a pushout lies in one of its sides. -/
theorem edge_cover (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) (e : Edge X₄) :
    Function.Surjective (baseMap f₂₄ ≫ e.1).toOrderHom ∨
      Function.Surjective (baseMap f₃₄ ≫ e.1).toOrderHom := by
  by_contra! h
  have w : baseMap f₁₂ ≫ baseMap f₂₄ = baseMap f₁₃ ≫ baseMap f₃₄ := congrArg baseMap hP.w
  have w₀ : (baseMap f₂₄ ≫ e.1).toOrderHom ((baseMap f₁₂).toOrderHom 0) =
      (baseMap f₃₄ ≫ e.1).toOrderHom ((baseMap f₁₃).toOrderHom 0) :=
    congrArg (fun φ => e.1.toOrderHom (φ.toOrderHom 0)) w
  have key : ∀ v, e.1.toOrderHom v =
      (baseMap f₂₄ ≫ e.1).toOrderHom ((baseMap f₁₂).toOrderHom 0) := fun v => by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := vertex_cover hP v
    · exact eq_const_of_not_surjective h.1 a _
    · exact (eq_const_of_not_surjective h.2 b _).trans w₀.symm
  obtain ⟨x, hx⟩ := e.2 0
  obtain ⟨y, hy⟩ := e.2 1
  exact absurd (hx.symm.trans ((key x).trans ((key y).symm.trans hy))) (by decide)

/-- An edge of a pushout that lies in both sides lies in their common part. -/
theorem surjective_of_both (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) (e : Edge X₄)
    (h₂ : Function.Surjective (baseMap f₂₄ ≫ e.1).toOrderHom)
    (h₃ : Function.Surjective (baseMap f₃₄ ≫ e.1).toOrderHom) :
    Function.Surjective (baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1).toOrderHom := by
  by_contra h
  have w : baseMap f₁₂ ≫ baseMap f₂₄ = baseMap f₁₃ ≫ baseMap f₃₄ := congrArg baseMap hP.w
  set ε := (baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1).toOrderHom 0
  have h₁ : baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1 = SimplexCategory.const _ ⦋1⦌ ε :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x => eq_const_of_not_surjective h x 0))
  obtain ⟨p, hp₂, hp₃⟩ := exists_baseMap_comp_eq hP (baseMap f₂₄ ≫ e.1)
    (SimplexCategory.const _ ⦋1⦌ ε) h₁
  obtain ⟨q, hq₂, hq₃⟩ := exists_baseMap_comp_eq hP (SimplexCategory.const _ ⦋1⦌ ε)
    (baseMap f₃₄ ≫ e.1) (by
      rw [← Category.assoc, ← w, Category.assoc, h₁]
      rfl)
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 2, δ ≠ ε := exists_ne ε
  obtain ⟨a, ha⟩ := h₂ δ
  obtain ⟨b, hb⟩ := h₃ δ
  have pa : p.toOrderHom ((baseMap f₂₄).toOrderHom a) = δ :=
    (congrArg (fun φ => φ.toOrderHom a) hp₂).trans ha
  have pb : p.toOrderHom ((baseMap f₃₄).toOrderHom b) = ε := congrArg (fun φ => φ.toOrderHom b) hp₃
  have qa : q.toOrderHom ((baseMap f₂₄).toOrderHom a) = ε := congrArg (fun φ => φ.toOrderHom a) hq₂
  have qb : q.toOrderHom ((baseMap f₃₄).toOrderHom b) = δ :=
    (congrArg (fun φ => φ.toOrderHom b) hq₃).trans hb
  obtain hab | hab := le_total ((baseMap f₂₄).toOrderHom a) ((baseMap f₃₄).toOrderHom b)
  · exact hδ (le_antisymm (pa.symm.trans_le ((p.toOrderHom.monotone hab).trans_eq pb))
      (qa.symm.trans_le ((q.toOrderHom.monotone hab).trans_eq qb)))
  · exact hδ (le_antisymm (qb.symm.trans_le ((q.toOrderHom.monotone hab).trans_eq qa))
      (pb.symm.trans_le ((p.toOrderHom.monotone hab).trans_eq pa)))

/-- Maps out of the label of a pushout at an edge are determined by their restrictions to the labels
of the sides in which the edge lies. -/
theorem label_hom_ext (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) {e : Edge X₄} {V : Theta n}
    {u u' : label X₄ e ⟶ V}
    (h₂ : ∀ (d : Edge X₂) (h : baseMap f₂₄ ≫ e.1 = d.1), labelMap f₂₄ h ≫ u = labelMap f₂₄ h ≫ u')
    (h₃ : ∀ (d : Edge X₃) (h : baseMap f₃₄ ≫ e.1 = d.1), labelMap f₃₄ h ≫ u = labelMap f₃₄ h ≫ u') :
    u = u' := by
  have key : toSuspend e.1 (fun _ => u) = toSuspend e.1 (fun _ => u') := by
    refine hP.hom_ext (suspend_hom_ext rfl fun d h h' => ?_)
      (suspend_hom_ext rfl fun d h h' => ?_)
    · have hd : baseMap f₂₄ ≫ e.1 = d.1 := (Category.comp_id _).symm.trans h
      rw [labelMap_comp_toSuspend f₂₄ e.2 hd, labelMap_comp_toSuspend f₂₄ e.2 hd, h₂ d hd]
    · have hd : baseMap f₃₄ ≫ e.1 = d.1 := (Category.comp_id _).symm.trans h
      rw [labelMap_comp_toSuspend f₃₄ e.2 hd, labelMap_comp_toSuspend f₃₄ e.2 hd, h₃ d hd]
  exact (labelMap_toSuspend _ _ e.2).symm.trans ((labelMap_congr key (d := e) (e := suspendEdge V)
    (baseMap_toSuspend _ _)).trans (labelMap_toSuspend _ _ e.2))

/-- Maps out of the labels at an edge of a pushout can be glued: there is a map out of the label of
the pushout with given restrictions to the labels of the sides in which the edge lies. -/
theorem exists_labelMap_comp_eq (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) (e : Edge X₄) {V : Theta n}
    (u₂ : ∀ h : Function.Surjective (baseMap f₂₄ ≫ e.1).toOrderHom, label X₂ ⟨_, h⟩ ⟶ V)
    (u₃ : ∀ h : Function.Surjective (baseMap f₃₄ ≫ e.1).toOrderHom, label X₃ ⟨_, h⟩ ⟶ V)
    (w : ∀ (d : Edge X₁) (h₂) (h₃) (h₂' : baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1 = d.1)
      (h₃' : baseMap f₁₃ ≫ baseMap f₃₄ ≫ e.1 = d.1),
      labelMap f₁₂ (e := ⟨_, h₂⟩) h₂' ≫ u₂ h₂ = labelMap f₁₃ (e := ⟨_, h₃⟩) h₃' ≫ u₃ h₃) :
    ∃ u : label X₄ e ⟶ V, (∀ h, labelMap f₂₄ (d := ⟨_, h⟩) rfl ≫ u = u₂ h) ∧
      ∀ h, labelMap f₃₄ (d := ⟨_, h⟩) rfl ≫ u = u₃ h := by
  have hb : baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1 = baseMap f₁₃ ≫ baseMap f₃₄ ≫ e.1 :=
    congrArg (· ≫ e.1) (congrArg baseMap hP.w)
  have w' : f₁₂ ≫ toSuspend (baseMap f₂₄ ≫ e.1) u₂ = f₁₃ ≫ toSuspend (baseMap f₃₄ ≫ e.1) u₃ := by
    refine suspend_hom_ext hb fun d h h' => ?_
    have h₂' : baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1 = d.1 := (Category.comp_id _).symm.trans h
    have h₃' : baseMap f₁₃ ≫ baseMap f₃₄ ≫ e.1 = d.1 := (Category.comp_id _).symm.trans h'
    have h₂ := surjective_of_comp_eq h₂'
    have h₃ := surjective_of_comp_eq h₃'
    rw [labelMap_comp_toSuspend f₁₂ h₂ h₂', labelMap_comp_toSuspend f₁₃ h₃ h₃']
    exact w d h₂ h₃ h₂' h₃'
  have hG : baseMap (hP.desc _ _ w') ≫ (suspendEdge V).1 = e.1 :=
    (Category.comp_id _).trans (base_hom_ext hP (congrArg baseMap (hP.inl_desc _ _ w'))
      (congrArg baseMap (hP.inr_desc _ _ w')))
  refine ⟨labelMap (hP.desc _ _ w') hG, fun h => ?_, fun h => ?_⟩
  · exact (labelMap_comp f₂₄ (hP.desc _ _ w') (c := ⟨_, h⟩) rfl hG
      ((Category.assoc _ _ _).trans (congrArg (baseMap f₂₄ ≫ ·) hG))).symm.trans
        ((labelMap_congr (hP.inl_desc _ _ w') _).trans (labelMap_toSuspend _ _ h))
  · exact (labelMap_comp f₃₄ (hP.desc _ _ w') (c := ⟨_, h⟩) rfl hG
      ((Category.assoc _ _ _).trans (congrArg (baseMap f₃₄ ≫ ·) hG))).symm.trans
        ((labelMap_congr (hP.inr_desc _ _ w') _).trans (labelMap_toSuspend _ _ h))

/-- Over an edge that lies in both sides of a pushout, the labels form a pushout square. -/
theorem isPushout_labelMap (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) {e₁ : Edge X₁} {e₂ : Edge X₂}
    {e₃ : Edge X₃} {e₄ : Edge X₄} (h₁₂ : baseMap f₁₂ ≫ e₂.1 = e₁.1)
    (h₁₃ : baseMap f₁₃ ≫ e₃.1 = e₁.1) (h₂₄ : baseMap f₂₄ ≫ e₄.1 = e₂.1)
    (h₃₄ : baseMap f₃₄ ≫ e₄.1 = e₃.1) :
    IsPushout (labelMap f₁₂ h₁₂) (labelMap f₁₃ h₁₃) (labelMap f₂₄ h₂₄) (labelMap f₃₄ h₃₄) := by
  obtain ⟨e₂, he₂⟩ := e₂
  obtain ⟨e₃, he₃⟩ := e₃
  dsimp only at h₂₄ h₃₄
  subst h₂₄ h₃₄
  have h₁₄ : baseMap (f₁₂ ≫ f₂₄) ≫ e₄.1 = e₁.1 := (Category.assoc _ _ _).trans h₁₂
  have h₁₄' : baseMap (f₁₃ ≫ f₃₄) ≫ e₄.1 = e₁.1 := (Category.assoc _ _ _).trans h₁₃
  have key : ∀ s : PushoutCocone (labelMap f₁₂ h₁₂) (labelMap f₁₃ h₁₃), ∃ u : label X₄ e₄ ⟶ s.pt,
      labelMap f₂₄ (d := ⟨_, he₂⟩) rfl ≫ u = s.inl ∧
        labelMap f₃₄ (d := ⟨_, he₃⟩) rfl ≫ u = s.inr := fun s => by
    obtain ⟨u, h₂, h₃⟩ := exists_labelMap_comp_eq hP e₄ (fun _ => s.inl) (fun _ => s.inr)
      fun d _ _ h _ => by
        obtain rfl : e₁ = d := Subtype.ext (h₁₂.symm.trans h)
        exact s.condition
    exact ⟨u, h₂ he₂, h₃ he₃⟩
  choose desc hdesc using key
  refine ⟨⟨(labelMap_comp f₁₂ f₂₄ h₁₂ _ h₁₄).symm.trans ((labelMap_congr hP.w h₁₄).trans
    (labelMap_comp f₁₃ f₃₄ h₁₃ _ h₁₄'))⟩, ⟨PushoutCocone.IsColimit.mk _ desc
      (fun s => (hdesc s).1) (fun s => (hdesc s).2) fun s m h₂ h₃ =>
        label_hom_ext hP (fun d h => ?_) fun d h => ?_⟩⟩
  · obtain rfl : (⟨_, he₂⟩ : Edge X₂) = d := Subtype.ext h
    exact h₂.trans (hdesc s).1.symm
  · obtain rfl : (⟨_, he₃⟩ : Edge X₃) = d := Subtype.ext h
    exact h₃.trans (hdesc s).2.symm

/-- Over an edge that lies in only one side of a pushout, the map of labels is an isomorphism. -/
theorem isIso_labelMap (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) {e₂ : Edge X₂} {e₄ : Edge X₄}
    (h₂₄ : baseMap f₂₄ ≫ e₄.1 = e₂.1)
    (h₃ : ¬ Function.Surjective (baseMap f₃₄ ≫ e₄.1).toOrderHom) : IsIso (labelMap f₂₄ h₂₄) := by
  obtain ⟨e₂, he₂⟩ := e₂
  dsimp only at h₂₄
  subst h₂₄
  obtain ⟨r, hr, -⟩ := exists_labelMap_comp_eq hP e₄ (V := label X₂ ⟨_, he₂⟩) (fun _ => 𝟙 _)
    (fun h => absurd h h₃) (fun _ _ h => absurd h h₃)
  refine ⟨r, hr he₂, label_hom_ext hP (fun d h => ?_) fun d h => ?_⟩
  · obtain ⟨d, hd⟩ := d
    dsimp only at h
    subst h
    rw [← Category.assoc, hr hd, Category.id_comp, Category.comp_id]
  · have := d.2
    rw [← h] at this
    exact absurd this h₃

end Pushout

section Inert

variable {R S T : Theta (n + 1)}

/-- An inert map is injective on vertices. -/
theorem baseMap_injective {f : S ⟶ T} (hf : inert (n + 1) f) :
    Function.Injective (baseMap f).toOrderHom := by
  obtain ⟨c, hc⟩ := hf.1
  intro x y hxy
  have h := congrArg Fin.val hxy
  rw [hc, hc] at h
  exact Fin.ext (Nat.add_left_cancel h)

/-- The vertices of the source of an inert map are the vertices of the target between the first one
and the last one. -/
theorem exists_vertex_of_inert {f : S ⟶ T} (hf : inert (n + 1) f)
    {v : Fin (T.toWreath.base.unop.len + 1)} (h₀ : (baseMap f).toOrderHom 0 ≤ v)
    (h₁ : v ≤ (baseMap f).toOrderHom (Fin.last _)) : ∃ x, (baseMap f).toOrderHom x = v := by
  obtain ⟨c, hc⟩ := hf.1
  rw [Fin.le_def, hc] at h₀ h₁
  exact ⟨⟨v - c, by simp at h₁; omega⟩, Fin.ext ((hc _).trans (Nat.add_sub_cancel'
    ((Nat.le_add_right c _).trans h₀)))⟩

/-- Every edge of the source of an inert map lies in an edge of the target. -/
theorem exists_edge_of_inert {f : S ⟶ T} (hf : inert (n + 1) f) (d : Edge S) :
    ∃ e : Edge T, baseMap f ≫ e.1 = d.1 := by
  classical
  let g : T.toWreath.base.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun y => if ∃ x, d.1.toOrderHom x = 1 ∧ (baseMap f).toOrderHom x ≤ y then 1 else 0,
      fun y z hyz => by
        dsimp only
        split_ifs with h h'
        exacts [le_rfl, absurd (h.imp fun x hx => ⟨hx.1, hx.2.trans hyz⟩) h', Fin.zero_le _,
          le_rfl]⟩
  have hg : baseMap f ≫ g = d.1 := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    change (if ∃ y, d.1.toOrderHom y = 1 ∧ (baseMap f).toOrderHom y ≤ (baseMap f).toOrderHom x
      then (1 : Fin 2) else 0) = d.1.toOrderHom x
    split_ifs with h
    · obtain ⟨y, hy, hyx⟩ := h
      have hyx' : y ≤ x := ((baseMap f).toOrderHom.monotone.strictMono_of_injective
        (baseMap_injective hf)).le_iff_le.1 hyx
      exact le_antisymm (hy.symm.trans_le (d.1.toOrderHom.monotone hyx')) (Fin.le_last _)
    · obtain hx | hx := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (d.1.toOrderHom x)
      exacts [hx.symm, absurd ⟨x, hx, le_rfl⟩ h]
  exact ⟨⟨g, surjective_of_comp_eq hg⟩, hg⟩

/-- An edge of the source of an inert map lies in only one edge of the target. -/
theorem edge_ext_of_inert {f : S ⟶ T} (hf : inert (n + 1) f) {d : Edge S} {e e' : Edge T}
    (h : baseMap f ≫ e.1 = d.1) (h' : baseMap f ≫ e'.1 = d.1) : e = e' := by
  obtain ⟨c, hc⟩ := hf.1
  obtain ⟨x, hx⟩ := d.2 0
  obtain ⟨y, hy⟩ := d.2 1
  have key : ∀ e : Edge T, baseMap f ≫ e.1 = d.1 → ∀ v, e.1.toOrderHom v =
      if h : v.val < c then 0 else if h' : v.val - c < S.toWreath.base.unop.len + 1 then
        d.1.toOrderHom ⟨v.val - c, h'⟩ else 1 := fun e h v => by
    have he : ∀ x, e.1.toOrderHom ((baseMap f).toOrderHom x) = d.1.toOrderHom x := fun x =>
      congrArg (fun φ => φ.toOrderHom x) h
    split_ifs with h₁ h₂
    · refine le_antisymm (((e.1.toOrderHom.monotone ?_).trans_eq (he x)).trans_eq hx)
        (Fin.zero_le _)
      exact Fin.le_def.2 (by rw [hc]; omega)
    · rw [← he]
      exact congrArg _ (Fin.ext (by rw [hc]; dsimp only; omega))
    · refine le_antisymm (Fin.le_last _) (hy.symm.trans_le ((he y).symm.trans_le
        (e.1.toOrderHom.monotone ?_)))
      exact Fin.le_def.2 (by rw [hc]; omega)
  exact Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v =>
    (key e h v).trans (key e' h' v).symm)))

/-- **Maps into the source of an inert map** are the maps into its target with vertices in the
source and with labels, at the edges of the source, that factor through the labels of the source. -/
theorem exists_lift_of_inert {f : S ⟶ T} (hf : inert (n + 1) f) (x : R ⟶ T)
    (hb : ∀ v, ∃ c, (baseMap f).toOrderHom c = (baseMap x).toOrderHom v)
    (hl : ∀ (c : Edge R) (d : Edge S) (e : Edge T) (h : baseMap f ≫ e.1 = d.1)
      (h' : baseMap x ≫ e.1 = c.1), ∃ v : label R c ⟶ label S d, v ≫ labelMap f h = labelMap x h') :
    ∃ l : R ⟶ S, l ≫ f = x := by
  choose c hc using hb
  let φ : R.toWreath.base.unop ⟶ S.toWreath.base.unop := SimplexCategory.Hom.mk
    ⟨c, fun x y hxy => ((baseMap f).toOrderHom.monotone.strictMono_of_injective
      (baseMap_injective hf)).le_iff_le.1 (by
        rw [hc, hc]
        exact (baseMap _).toOrderHom.monotone hxy)⟩
  have hφ : φ ≫ baseMap f = baseMap x := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hc))
  have key : ∀ (c : Edge R) (d : Edge S), φ ≫ d.1 = c.1 → ∃ v : label R c ⟶ label S d,
      ∀ (e : Edge T) (h : baseMap f ≫ e.1 = d.1) (h' : baseMap x ≫ e.1 = c.1),
        v ≫ labelMap f h = labelMap x h' := fun c d hcd => by
    obtain ⟨e, he⟩ := exists_edge_of_inert hf d
    obtain ⟨v, hv⟩ := hl c d e he (by rw [← hφ, Category.assoc, he, hcd])
    refine ⟨v, fun e' h h' => ?_⟩
    obtain rfl := edge_ext_of_inert hf he h
    exact hv
  choose v hv using key
  obtain ⟨l, hl, hlv⟩ := exists_hom_of_labels φ v
  refine ⟨l, hom_ext_labels ((congrArg (· ≫ baseMap f) hl).trans hφ) fun c e h h' => ?_⟩
  have h₁ : baseMap l ≫ baseMap f ≫ e.1 = c.1 := (Category.assoc _ _ _).symm.trans h
  rw [labelMap_comp l f (d := ⟨_, surjective_of_comp_eq h₁⟩) h₁ rfl h, hlv _ _ h₁ (hl ▸ h₁)]
  exact hv _ _ _ _ _ _

end Inert

theorem hom_ext_zero {S T : Theta 0} (f g : S ⟶ T) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)

/-- Inert maps are monomorphisms. -/
theorem mono_of_inert : ∀ {n : ℕ} {S T : Theta n} {f : S ⟶ T}, inert n f → Mono f
  | 0, _, _, _, _ => ⟨fun _ _ _ => hom_ext_zero _ _⟩
  | n + 1, S, T, f, hf => by
    refine ⟨fun {R} a b hab => ?_⟩
    refine hom_ext_labels (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
      baseMap_injective hf (congrArg (fun φ => (baseMap φ).toOrderHom x) hab)))) fun c d h h' => ?_
    obtain ⟨e, he⟩ := exists_edge_of_inert hf d
    have := mono_of_inert (inert_labelMap hf he)
    have ha : baseMap (a ≫ f) ≫ e.1 = c.1 :=
      (Category.assoc _ _ _).trans ((congrArg (baseMap a ≫ ·) he).trans h)
    have hb : baseMap (b ≫ f) ≫ e.1 = c.1 :=
      (Category.assoc _ _ _).trans ((congrArg (baseMap b ≫ ·) he).trans h')
    rw [← cancel_mono (labelMap f he), ← labelMap_comp a f h he ha, ← labelMap_comp b f h' he hb]
    exact labelMap_congr hab ha

namespace IsSegalCovering

variable {sq : Square (Theta (n + 1))}

/-- **The labels of a Segal covering**: over an edge that lies in both sides they form a Segal
covering. -/
theorem label (hsq : IsSegalCovering sq) {e₁ : Edge sq.X₁} {e₂ : Edge sq.X₂} {e₃ : Edge sq.X₃}
    {e₄ : Edge sq.X₄} (h₁₂ : baseMap sq.f₁₂ ≫ e₂.1 = e₁.1) (h₁₃ : baseMap sq.f₁₃ ≫ e₃.1 = e₁.1)
    (h₂₄ : baseMap sq.f₂₄ ≫ e₄.1 = e₂.1) (h₃₄ : baseMap sq.f₃₄ ≫ e₄.1 = e₃.1) :
    IsSegalCovering
      { X₁ := Theta.label sq.X₁ e₁
        X₂ := Theta.label sq.X₂ e₂
        X₃ := Theta.label sq.X₃ e₃
        X₄ := Theta.label sq.X₄ e₄
        f₁₂ := labelMap sq.f₁₂ h₁₂
        f₁₃ := labelMap sq.f₁₃ h₁₃
        f₂₄ := labelMap sq.f₂₄ h₂₄
        f₃₄ := labelMap sq.f₃₄ h₃₄
        fac := (isPushout_labelMap hsq.1 h₁₂ h₁₃ h₂₄ h₃₄).w } := by
  obtain ⟨hP, i₁₂, i₁₃, i₂₄, i₃₄, i₁₄⟩ := hsq
  refine ⟨isPushout_labelMap hP h₁₂ h₁₃ h₂₄ h₃₄, inert_labelMap i₁₂ h₁₂, inert_labelMap i₁₃ h₁₃,
    inert_labelMap i₂₄ h₂₄, inert_labelMap i₃₄ h₃₄, ?_⟩
  have h₁₄ : baseMap (sq.f₁₂ ≫ sq.f₂₄) ≫ e₄.1 = e₁.1 :=
    (Category.assoc _ _ _).trans ((congrArg (baseMap sq.f₁₂ ≫ ·) h₂₄).trans h₁₂)
  have := inert_labelMap i₁₄ h₁₄
  rwa [labelMap_comp _ _ h₁₂ h₂₄] at this

end IsSegalCovering

/-- **A Segal covering is a pullback square.** -/
theorem IsSegalCovering.isPullback : ∀ {n : ℕ} {sq : Square (Theta n)}, IsSegalCovering sq →
    IsPullback sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄
  | 0, sq, _ => ⟨⟨sq.fac⟩, ⟨PullbackCone.IsLimit.mk _
      (fun _ => Quiver.Hom.op (Discrete.eqToHom (Subsingleton.elim _ _)))
      (fun _ => hom_ext_zero _ _) (fun _ => hom_ext_zero _ _) fun _ _ _ _ => hom_ext_zero _ _⟩⟩
  | n + 1, sq, hsq => by
    have i₂₄ := hsq.2.2.2.1
    have := mono_of_inert hsq.2.1
    have := mono_of_inert hsq.2.2.2.2.1
    have key : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄, ∃ l : s.pt ⟶ sq.X₁, l ≫ sq.f₁₂ = s.fst := by
      refine fun s => exists_lift_of_inert hsq.2.1 s.fst (fun v => ?_) fun c e₁ e₂ h₁₂ h₂ => ?_
      · obtain ⟨c, hc⟩ := exists_vertex_of_eq hsq.1 (a := (baseMap s.fst).toOrderHom v)
          (b := (baseMap s.snd).toOrderHom v)
          (congrArg (fun φ => (baseMap φ).toOrderHom v) s.condition)
        exact ⟨c, baseMap_injective i₂₄ hc⟩
      · obtain ⟨e₄, h₂₄⟩ := exists_edge_of_inert i₂₄ e₂
        have h₁₃ : baseMap sq.f₁₃ ≫ baseMap sq.f₃₄ ≫ e₄.1 = e₁.1 := by
          rw [← h₁₂, ← h₂₄]
          exact (congrArg (· ≫ e₄.1) (congrArg baseMap hsq.1.w)).symm
        have h₃ : baseMap s.snd ≫ baseMap sq.f₃₄ ≫ e₄.1 = c.1 := by
          rw [← h₂, ← h₂₄]
          exact (congrArg (· ≫ e₄.1) (congrArg baseMap s.condition)).symm
        obtain ⟨e₃, h₃₄⟩ : ∃ e₃ : Edge sq.X₃, baseMap sq.f₃₄ ≫ e₄.1 = e₃.1 :=
          ⟨⟨_, surjective_of_comp_eq h₁₃⟩, rfl⟩
        rw [h₃₄] at h₁₃ h₃
        have hL := (hsq.label h₁₂ h₁₃ h₂₄ h₃₄).isPullback
        have h₄ : baseMap (s.fst ≫ sq.f₂₄) ≫ e₄.1 = c.1 :=
          (Category.assoc _ _ _).trans ((congrArg (baseMap s.fst ≫ ·) h₂₄).trans h₂)
        have w : labelMap s.fst h₂ ≫ labelMap sq.f₂₄ h₂₄ =
            labelMap s.snd h₃ ≫ labelMap sq.f₃₄ h₃₄ :=
          (labelMap_comp _ _ h₂ h₂₄ h₄).symm.trans ((labelMap_congr s.condition h₄).trans
            (labelMap_comp _ _ h₃ h₃₄ _))
        exact ⟨hL.lift _ _ w, hL.lift_fst _ _ _⟩
    choose l hl using key
    exact ⟨⟨hsq.1.w⟩, ⟨PullbackCone.IsLimit.mk _ l hl
      (fun s => by
        rw [← cancel_mono sq.f₃₄, Category.assoc, ← hsq.1.w, ← Category.assoc, hl, s.condition])
      fun s m h _ => by rw [← cancel_mono sq.f₁₂, h, hl]⟩⟩

end CategoryTheory.Theta
