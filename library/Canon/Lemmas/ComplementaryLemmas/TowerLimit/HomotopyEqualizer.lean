import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.UnitInterval

/-!
# Homotopy equalisers of continuous maps

The homotopy equaliser of two maps `f, g : A → B` is the space of the points `a` of `A` with a path
from `f a` to `g a`.  It is homotopy invariant: homotopy equivalences `A → A'` and `B → B'` that
commute with the maps induce a homotopy equivalence of the homotopy equalisers.
-/

open unitInterval ContinuousMap

namespace ComplementaryLemmas

variable {A A' A'' B B' B'' X Y Z W : Type*} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace A''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

theorem homotopic_of_eq {f g : C(X, Y)} (h : ∀ x, f x = g x) : f.Homotopic g :=
  ContinuousMap.ext h ▸ Homotopic.refl f

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
theorem isHomotopyEquiv_of_homotopic {f g : C(X, Y)} (hf : IsHomotopyEquiv f)
    (H : f.Homotopic g) : IsHomotopyEquiv g := by
  obtain ⟨k, h₁, h₂⟩ := hf
  exact ⟨k, (Homotopic.comp (.refl k) H.symm).trans h₁,
    (Homotopic.comp H.symm (.refl k)).trans h₂⟩

/-- The homotopy equivalences satisfy the two-out-of-six property, for the first map. -/
theorem isHomotopyEquiv_of_two_out_of_six {f : C(X, Y)} {g : C(Y, Z)} {h : C(Z, W)}
    (hgf : IsHomotopyEquiv (g.comp f)) (hhg : IsHomotopyEquiv (h.comp g)) :
    IsHomotopyEquiv f := by
  obtain ⟨a, ha, ha'⟩ := hgf
  obtain ⟨b, hb, -⟩ := hhg
  have e₁ : ((ContinuousMap.id Y).comp (f.comp (a.comp g))).Homotopic
      ((b.comp (h.comp g)).comp (f.comp (a.comp g))) := Homotopic.comp hb.symm (.refl _)
  have e₂ : ((b.comp h).comp (((g.comp f).comp a).comp g)).Homotopic
      ((b.comp h).comp ((ContinuousMap.id Z).comp g)) :=
    Homotopic.comp (.refl _) (Homotopic.comp ha' (.refl _))
  exact ⟨a.comp g, ha, e₁.trans (e₂.trans hb)⟩

theorem isHomotopyEquiv_id (X : Type*) [TopologicalSpace X] :
    IsHomotopyEquiv (ContinuousMap.id X) :=
  ⟨.id X, .refl _, .refl _⟩

/-- Homotopy equivalences compose. -/
theorem isHomotopyEquiv_comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsHomotopyEquiv g)
    (hf : IsHomotopyEquiv f) : IsHomotopyEquiv (g.comp f) := by
  obtain ⟨k, h₁, h₂⟩ := hf
  obtain ⟨l, h₃, h₄⟩ := hg
  have e₁ : (k.comp ((l.comp g).comp f)).Homotopic (k.comp ((ContinuousMap.id Y).comp f)) :=
    Homotopic.comp (.refl _) (Homotopic.comp h₃ (.refl _))
  have e₂ : (g.comp ((f.comp k).comp l)).Homotopic (g.comp ((ContinuousMap.id Y).comp l)) :=
    Homotopic.comp (.refl _) (Homotopic.comp h₂ (.refl _))
  exact ⟨k.comp l, e₁.trans h₁, e₂.trans h₄⟩

/-- If a composite and its second map are homotopy equivalences, so is the first map. -/
theorem isHomotopyEquiv_of_comp_right {g : C(Y, Z)} {f : C(X, Y)} (hg : IsHomotopyEquiv g)
    (hgf : IsHomotopyEquiv (g.comp f)) : IsHomotopyEquiv f := by
  obtain ⟨l, h₃, h₄⟩ := hg
  exact isHomotopyEquiv_of_two_out_of_six (h := l) hgf ⟨.id Y, h₃, h₃⟩

/-- If a composite and its first map are homotopy equivalences, so is the second map. -/
theorem isHomotopyEquiv_of_comp_left {g : C(Y, Z)} {f : C(X, Y)} (hf : IsHomotopyEquiv f)
    (hgf : IsHomotopyEquiv (g.comp f)) : IsHomotopyEquiv g := by
  obtain ⟨k, h₁, h₂⟩ := hf
  have e : ((g.comp f).comp k).Homotopic (g.comp (.id Y)) := Homotopic.comp (.refl g) h₂
  exact isHomotopyEquiv_of_homotopic (isHomotopyEquiv_comp hgf ⟨f, h₂, h₁⟩) e

/-- The homotopy equivalences satisfy the two-out-of-six property, for the last map. -/
theorem isHomotopyEquiv_last_of_two_out_of_six {f : C(X, Y)} {g : C(Y, Z)} {h : C(Z, W)}
    (hgf : IsHomotopyEquiv (g.comp f)) (hhg : IsHomotopyEquiv (h.comp g)) :
    IsHomotopyEquiv h :=
  isHomotopyEquiv_of_comp_left
    (isHomotopyEquiv_of_comp_left (isHomotopyEquiv_of_two_out_of_six hgf hhg) hgf) hhg

/-- The homotopy equaliser of two maps `f, g : A → B`: the points `a` of `A` with a path in `B` from
`f a` to `g a`. -/
@[ext]
structure HomotopyEqualizer (f g : C(A, B)) where
  /-- The point of `A`. -/
  pt : A
  /-- The path in `B`. -/
  path : C(I, B)
  source : path 0 = f pt
  target : path 1 = g pt

namespace HomotopyEqualizer

variable {f g : C(A, B)} {f' g' : C(A', B')} {f'' g'' : C(A'', B'')}

instance : TopologicalSpace (HomotopyEqualizer f g) :=
  .induced (fun p => (p.pt, p.path)) inferInstance

theorem continuous_pt_path : Continuous fun p : HomotopyEqualizer f g => (p.pt, p.path) :=
  continuous_induced_dom

theorem continuous_pt : Continuous (pt : HomotopyEqualizer f g → A) :=
  continuous_fst.comp continuous_pt_path

/-- The evaluation of the paths of a homotopy equaliser is continuous. -/
theorem continuous_eval {a : Z → HomotopyEqualizer f g} {t : Z → I} (ha : Continuous a)
    (ht : Continuous t) : Continuous fun z => (a z).path (t z) :=
  (continuous_snd.comp (continuous_pt_path.comp ha)).eval ht

/-- The map into a homotopy equaliser with given points and paths. -/
def lift (a : C(Z, A)) (γ : C(Z × I, B)) (h₀ : ∀ z, γ (z, 0) = f (a z))
    (h₁ : ∀ z, γ (z, 1) = g (a z)) : C(Z, HomotopyEqualizer f g) where
  toFun z := ⟨a z, γ.curry z, h₀ z, h₁ z⟩
  continuous_toFun := continuous_induced_rng.2 (a.continuous.prodMk γ.curry.continuous)

/-- The map of homotopy equalisers induced by maps that commute with the given ones. -/
def map (α : C(A, A')) (β : C(B, B')) (hf : ∀ a, β (f a) = f' (α a))
    (hg : ∀ a, β (g a) = g' (α a)) : C(HomotopyEqualizer f g, HomotopyEqualizer f' g') where
  toFun p := ⟨α p.pt, β.comp p.path, (congrArg β p.source).trans (hf _),
    (congrArg β p.target).trans (hg _)⟩
  continuous_toFun := continuous_induced_rng.2 ((α.continuous.comp continuous_pt).prodMk
    ((continuous_postcomp β).comp (continuous_snd.comp continuous_pt_path)))

section Homotopies

variable {F G : C(A × I, B)}

/-- The path of a point `(a, s)` of the homotopy equaliser of two homotopies, extended to the real
line by the two homotopies at `a`, run from the time `s` back to the time `0`. -/
noncomputable def longPath (p : HomotopyEqualizer F G) (u : ℝ) : B :=
  if u ≤ 0 then F (p.pt.1, Set.projIcc 0 1 zero_le_one (p.pt.2 + u))
  else if u ≤ 1 then p.path (Set.projIcc 0 1 zero_le_one u)
  else G (p.pt.1, Set.projIcc 0 1 zero_le_one (p.pt.2 + 1 - u))

theorem longPath_of_nonpos (p : HomotopyEqualizer F G) {u : ℝ} (hu : u ≤ 0) :
    longPath p u = F (p.pt.1, Set.projIcc 0 1 zero_le_one (p.pt.2 + u)) :=
  if_pos hu

theorem longPath_coe (p : HomotopyEqualizer F G) (t : I) : longPath p t = p.path t := by
  rcases t.2.1.eq_or_lt with h | h
  · rw [longPath_of_nonpos p h.symm.le, ← h, add_zero, Set.projIcc_val,
      show t = 0 from Subtype.ext h.symm]
    exact p.source.symm
  · rw [longPath, if_neg h.not_ge, if_pos t.2.2, Set.projIcc_val]

theorem longPath_of_one_le (p : HomotopyEqualizer F G) {u : ℝ} (hu : 1 ≤ u) :
    longPath p u = G (p.pt.1, Set.projIcc 0 1 zero_le_one (p.pt.2 + 1 - u)) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, add_sub_cancel_right, Set.projIcc_val]
    exact (longPath_coe p 1).trans p.target
  · rw [longPath, if_neg (zero_lt_one.trans h).not_ge, if_neg h.not_ge]

theorem continuous_longPath :
    Continuous fun q : HomotopyEqualizer F G × ℝ => longPath q.1 q.2 := by
  have ha : Continuous fun q : HomotopyEqualizer F G × ℝ => q.1.pt.1 :=
    continuous_fst.comp (continuous_pt.comp continuous_fst)
  have hs : Continuous fun q : HomotopyEqualizer F G × ℝ => (q.1.pt.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_pt.comp continuous_fst))
  refine Continuous.if_le (F.continuous.comp (ha.prodMk
    (continuous_projIcc.comp (hs.add continuous_snd)))) (Continuous.if_le
      (continuous_eval continuous_fst (continuous_projIcc.comp continuous_snd))
      (G.continuous.comp (ha.prodMk (continuous_projIcc.comp
        ((hs.add continuous_const).sub continuous_snd)))) continuous_snd continuous_const ?_)
    continuous_snd continuous_const ?_
  · rintro ⟨p, u⟩ (rfl : u = 1)
    simpa using p.target
  · rintro ⟨p, u⟩ (rfl : u = 0)
    simpa using p.source.symm

/-- The part of the long path of a point `(a, s)` between the times `s - r s` of the two homotopies,
for `r` between `0` and `1`, as a path over the unit interval. -/
noncomputable def partialPath (p : HomotopyEqualizer F G) (r t : I) : B :=
  longPath p (-(r * p.pt.2) + t * (1 + 2 * (r * p.pt.2)))

theorem partialPath_zero (p : HomotopyEqualizer F G) (r : I) :
    partialPath p r 0 = F (p.pt.1, σ r * p.pt.2) := by
  have h : (0 : ℝ) ≤ r * p.pt.2 := mul_nonneg r.2.1 p.pt.2.2.1
  rw [partialPath, longPath_of_nonpos p (by simpa using h)]
  congr 2
  refine Eq.trans ?_ (Set.projIcc_val zero_le_one _)
  congr 1
  simp
  ring

theorem partialPath_one (p : HomotopyEqualizer F G) (r : I) :
    partialPath p r 1 = G (p.pt.1, σ r * p.pt.2) := by
  have h : (0 : ℝ) ≤ r * p.pt.2 := mul_nonneg r.2.1 p.pt.2.2.1
  rw [partialPath, longPath_of_one_le p (by simp; linarith)]
  congr 2
  refine Eq.trans ?_ (Set.projIcc_val zero_le_one _)
  congr 1
  simp
  ring

theorem partialPath_zero_left (p : HomotopyEqualizer F G) (t : I) :
    partialPath p 0 t = p.path t := by
  rw [partialPath, ← longPath_coe]
  simp

theorem partialPath_of_eq_zero (p : HomotopyEqualizer F G) (hp : p.pt.2 = 0) (r t : I) :
    partialPath p r t = p.path t := by
  rw [partialPath, ← longPath_coe, hp]
  simp

theorem continuous_partialPath :
    Continuous fun q : (I × HomotopyEqualizer F G) × I => partialPath q.1.2 q.1.1 q.2 := by
  have h : Continuous fun q : (I × HomotopyEqualizer F G) × I => (q.1.1 * q.1.2.pt.2 : ℝ) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_pt.comp (continuous_snd.comp continuous_fst))))
  exact continuous_longPath.comp ((continuous_snd.comp continuous_fst).prodMk
    (h.neg.add ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_const.mul h)))))

/-- The homotopy equaliser of two maps is a deformation retract of the homotopy equaliser of two
homotopies that start at them. -/
theorem isHomotopyEquiv_map_prodMk_zero (hf : ∀ a, f a = F (a, 0)) (hg : ∀ a, g a = G (a, 0)) :
    IsHomotopyEquiv (map (f := f) (g := g) (f' := F) (g' := G)
      ((ContinuousMap.id A).prodMk (.const A 0)) (.id B) hf hg) := by
  let ρ : C(HomotopyEqualizer F G, HomotopyEqualizer f g) :=
    lift ⟨fun p => p.pt.1, continuous_fst.comp continuous_pt⟩
      ⟨fun q => partialPath q.1 1 q.2, continuous_partialPath.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
      (fun p => (partialPath_zero p 1).trans (by simp [hf]))
      (fun p => (partialPath_one p 1).trans (by simp [hg]))
  let H : C(I × HomotopyEqualizer F G, HomotopyEqualizer F G) :=
    lift ⟨fun q => (q.2.pt.1, σ q.1 * q.2.pt.2), (continuous_fst.comp
        (continuous_pt.comp continuous_snd)).prodMk (Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_symm.comp continuous_fst)).mul
            (continuous_subtype_val.comp (continuous_snd.comp
              (continuous_pt.comp continuous_snd)))) _)⟩
      ⟨fun q => partialPath q.1.2 q.1.1 q.2, continuous_partialPath⟩
      (fun q => partialPath_zero q.2 q.1) (fun q => partialPath_one q.2 q.1)
  refine ⟨ρ, ?_, ?_⟩
  · have h : ρ.comp (map (f := f) (g := g) (f' := F) (g' := G)
        ((ContinuousMap.id A).prodMk (.const A 0)) (.id B) hf hg) = .id _ :=
      ContinuousMap.ext fun p => HomotopyEqualizer.ext rfl
        (ContinuousMap.ext fun t => partialPath_of_eq_zero _ rfl 1 t)
    rw [h]
  · refine Homotopic.symm ⟨⟨H, fun p => ?_, fun p => ?_⟩⟩
    · exact HomotopyEqualizer.ext (Prod.ext rfl (by simp [H, lift]))
        (ContinuousMap.ext fun t => partialPath_zero_left p t)
    · exact HomotopyEqualizer.ext (Prod.ext rfl (by simp [H, lift, map]))
        (ContinuousMap.ext fun t => rfl)

/-- The homotopy equaliser of two maps is a deformation retract of the homotopy equaliser of two
homotopies that end at them. -/
theorem isHomotopyEquiv_map_prodMk_one (hf : ∀ a, f a = F (a, 1)) (hg : ∀ a, g a = G (a, 1)) :
    IsHomotopyEquiv (map (f := f) (g := g) (f' := F) (g' := G)
      ((ContinuousMap.id A).prodMk (.const A 1)) (.id B) hf hg) := by
  let τ : C(A × I, A × I) := ⟨fun q => (q.1, σ q.2), by fun_prop⟩
  have hτ : ∀ q, τ (τ q) = q := fun q => Prod.ext rfl (symm_symm q.2)
  let m : C(HomotopyEqualizer (F.comp τ) (G.comp τ), HomotopyEqualizer F G) :=
    map τ (.id B) (fun _ => rfl) fun _ => rfl
  let m' : C(HomotopyEqualizer F G, HomotopyEqualizer (F.comp τ) (G.comp τ)) :=
    map τ (.id B) (fun q => (congrArg F (hτ q)).symm) fun q => (congrArg G (hτ q)).symm
  have hm : IsHomotopyEquiv m :=
    ⟨m', homotopic_of_eq fun p => HomotopyEqualizer.ext (hτ p.pt) rfl,
      homotopic_of_eq fun p => HomotopyEqualizer.ext (hτ p.pt) rfl⟩
  have hf' : ∀ a, f a = F.comp τ (a, 0) := fun a => (hf a).trans (by simp [τ])
  have hg' : ∀ a, g a = G.comp τ (a, 0) := fun a => (hg a).trans (by simp [τ])
  exact isHomotopyEquiv_of_homotopic
    (isHomotopyEquiv_comp hm (isHomotopyEquiv_map_prodMk_zero hf' hg'))
    (homotopic_of_eq fun p => HomotopyEqualizer.ext (Prod.ext rfl (by simp [m, map, τ])) rfl)

end Homotopies

/-- A self-map of `B` that is homotopic to the identity induces a homotopy equivalence. -/
theorem isHomotopyEquiv_map_of_homotopic_id_right {θ : C(B, B)}
    (hθ : (ContinuousMap.id B).Homotopic θ) :
    IsHomotopyEquiv (map (f := f) (g := g) (f' := θ.comp f) (g' := θ.comp g) (.id A) θ
      (fun _ => rfl) fun _ => rfl) := by
  obtain ⟨H⟩ := hθ
  let F : C(A × I, B) := ⟨fun q => H (q.2, f q.1), by fun_prop⟩
  let G : C(A × I, B) := ⟨fun q => H (q.2, g q.1), by fun_prop⟩
  let K : C(I × HomotopyEqualizer f g, HomotopyEqualizer F G) :=
    lift ⟨fun q => (q.2.pt, q.1), (continuous_pt.comp continuous_snd).prodMk continuous_fst⟩
      ⟨fun q => H (q.1.1, q.1.2.path q.2), H.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_eval (continuous_snd.comp continuous_fst) continuous_snd))⟩
      (fun q => congrArg (fun b => H (q.1, b)) q.2.source)
      (fun q => congrArg (fun b => H (q.1, b)) q.2.target)
  refine isHomotopyEquiv_of_comp_right (g := map (f := θ.comp f) (g := θ.comp g) (f' := F)
    (g' := G) ((ContinuousMap.id A).prodMk (.const A 1)) (.id B) (fun a => (H.apply_one _).symm)
      fun a => (H.apply_one _).symm) (isHomotopyEquiv_map_prodMk_one _ _) ?_
  refine isHomotopyEquiv_of_homotopic (isHomotopyEquiv_map_prodMk_zero (F := F) (G := G)
    (fun a => (H.apply_zero _).symm) fun a => (H.apply_zero _).symm)
      ⟨⟨K, fun p => ?_, fun p => ?_⟩⟩
  · exact HomotopyEqualizer.ext rfl (ContinuousMap.ext fun t => H.apply_zero _)
  · exact HomotopyEqualizer.ext rfl (ContinuousMap.ext fun t => H.apply_one _)

/-- A self-map of `A` that is homotopic to the identity induces a homotopy equivalence. -/
theorem isHomotopyEquiv_map_of_homotopic_id_left {θ : C(A, A)}
    (hθ : (ContinuousMap.id A).Homotopic θ) :
    IsHomotopyEquiv (map (f := f.comp θ) (g := g.comp θ) (f' := f) (g' := g) θ (.id B)
      (fun _ => rfl) fun _ => rfl) := by
  obtain ⟨H⟩ := hθ
  let K : C(A × I, A) := ⟨fun q => H (q.2, q.1), by fun_prop⟩
  let R : C(HomotopyEqualizer (f.comp K) (g.comp K), HomotopyEqualizer f g) :=
    map K (.id B) (fun _ => rfl) fun _ => rfl
  have h₀ := isHomotopyEquiv_map_prodMk_zero (f := f) (g := g) (F := f.comp K) (G := g.comp K)
    (fun a => congrArg f (H.apply_zero a).symm) (fun a => congrArg g (H.apply_zero a).symm)
  have h₁ := isHomotopyEquiv_map_prodMk_one (f := f.comp θ) (g := g.comp θ) (F := f.comp K)
    (G := g.comp K) (fun a => congrArg f (H.apply_one a).symm)
    (fun a => congrArg g (H.apply_one a).symm)
  have hR : IsHomotopyEquiv R := isHomotopyEquiv_of_comp_left h₀
    (isHomotopyEquiv_of_homotopic (isHomotopyEquiv_id _)
      (homotopic_of_eq fun p => HomotopyEqualizer.ext (H.apply_zero p.pt).symm rfl))
  exact isHomotopyEquiv_of_homotopic (isHomotopyEquiv_comp hR h₁)
    (homotopic_of_eq fun p => HomotopyEqualizer.ext (H.apply_one p.pt) rfl)

/-- A homotopy equivalence of the targets of two maps induces a homotopy equivalence. -/
theorem isHomotopyEquiv_map_right {β : C(B, B')} {f₁ g₁ : C(A, B')} (hf : ∀ a, β (f a) = f₁ a)
    (hg : ∀ a, β (g a) = g₁ a) (hβ : IsHomotopyEquiv β) :
    IsHomotopyEquiv (map (f' := f₁) (g' := g₁) (.id A) β hf hg) := by
  obtain rfl : β.comp f = f₁ := ContinuousMap.ext hf
  obtain rfl : β.comp g = g₁ := ContinuousMap.ext hg
  obtain ⟨β', h₁, h₂⟩ := hβ
  exact isHomotopyEquiv_of_two_out_of_six
    (g := map (f' := β'.comp (β.comp f)) (g' := β'.comp (β.comp g)) (.id A) β' (fun _ => rfl)
      fun _ => rfl)
    (h := map (f' := β.comp (β'.comp (β.comp f))) (g' := β.comp (β'.comp (β.comp g))) (.id A) β
      (fun _ => rfl) fun _ => rfl)
    (isHomotopyEquiv_map_of_homotopic_id_right h₁.symm)
    (isHomotopyEquiv_map_of_homotopic_id_right (f := β.comp f) (g := β.comp g) h₂.symm)

/-- A homotopy equivalence of the sources of two maps induces a homotopy equivalence. -/
theorem isHomotopyEquiv_map_left {α : C(A', A)} (hα : IsHomotopyEquiv α) :
    IsHomotopyEquiv (map (f := f.comp α) (g := g.comp α) (f' := f) (g' := g) α (.id B)
      (fun _ => rfl) fun _ => rfl) := by
  obtain ⟨α', h₁, h₂⟩ := hα
  have h₃ := isHomotopyEquiv_map_of_homotopic_id_left (f := f) (g := g) h₂.symm
  have h₄ := isHomotopyEquiv_map_of_homotopic_id_left (f := f.comp α) (g := g.comp α) h₁.symm
  exact isHomotopyEquiv_last_of_two_out_of_six
    (f := map (f := ((f.comp α).comp α').comp α) (g := ((g.comp α).comp α').comp α)
      (f' := (f.comp α).comp α') (g' := (g.comp α).comp α') α (.id B) (fun _ => rfl) fun _ => rfl)
    (g := map (f' := f.comp α) (g' := g.comp α) α' (.id B) (fun _ => rfl) fun _ => rfl) h₄ h₃

/-- Homotopy equivalences of the spaces of two pairs of maps that commute with the maps induce a
homotopy equivalence of the homotopy equalisers. -/
theorem isHomotopyEquiv_map {α : C(A, A')} {β : C(B, B')} (hf : ∀ a, β (f a) = f' (α a))
    (hg : ∀ a, β (g a) = g' (α a)) (hα : IsHomotopyEquiv α) (hβ : IsHomotopyEquiv β) :
    IsHomotopyEquiv (map α β hf hg) :=
  isHomotopyEquiv_comp (isHomotopyEquiv_map_left (f := f') (g := g') hα)
    (isHomotopyEquiv_map_right (f₁ := f'.comp α) (g₁ := g'.comp α) hf hg hβ)

end HomotopyEqualizer

end ComplementaryLemmas
