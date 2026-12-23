import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator

/-!
# Pairings of line bundles

A pairing `Γ(M₁, W) × Γ(M₂, W) → Γ(M, W)` of invertible modules, bilinear over functions and taking
generators to generators, makes `M` the tensor product: near each point a section of `M` is one
product of sections, and a natural biadditive family in which functions move from one argument to
the other factors uniquely through the pairing. The family need not be linear over functions, so
this gives connections on `M` as well as maps out of `M`.

## Main results

* `IsGeneratorPairing.exists_extension`, `IsGeneratorPairing.ext`: the factorisation.
* `IsGeneratorPairing.exists_hom`: for a bilinear family it is a map of modules.
* `IsGeneratorPairing.exists_assoc`: pairings associate.
* `isGeneratorPairing_tmul`: the products of the tensor product form such a pairing.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M₁ M₂ M N : X.Modules}

/-- A pairing of sections, natural, bilinear over functions and taking generators to
generators. -/
structure IsGeneratorPairing (β : ∀ W : X.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
    M.res h (β W s t) = β W' (M₁.res h s) (M₂.res h t)
  /-- It is linear in the first section. -/
  smul_left : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
    β W (r • s) t = r • β W s t
  /-- It is linear in the second section. -/
  smul_right : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
    β W s (r • t) = r • β W s t
  /-- It takes generators to a generator. -/
  isGenerator : ∀ {W : X.Opens} {s : Γ(M₁, W)} {t : Γ(M₂, W)},
    IsGenerator M₁ s → IsGenerator M₂ t → IsGenerator M (β W s t)

/-- A natural biadditive family over the opens below `V₀` in which functions move between the
arguments. -/
structure IsBalancedFamily {V₀ : X.Opens}
    (F : ∀ W : X.Opens, W ≤ V₀ → Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(N, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {W W' : X.Opens} (hW : W ≤ V₀) (h : W' ≤ W) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
    N.res h (F W hW s t) = F W' (h.trans hW) (M₁.res h s) (M₂.res h t)
  /-- Functions move between the arguments. -/
  balanced : ∀ {W : X.Opens} (hW : W ≤ V₀) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
    F W hW (r • s) t = F W hW s (r • t)

namespace IsGeneratorPairing

variable {β : ∀ W : X.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W)} (hβ : IsGeneratorPairing β)
  (hM₁ : M₁.IsInvertible) (hM₂ : M₂.IsInvertible)

include hM₁ hM₂ in
/-- Near each point both modules have generators. -/
theorem exists_generators {W : X.Opens} {x : X} (hx : x ∈ W) :
    ∃ (W' : X.Opens) (_ : W' ≤ W) (e₁ : Γ(M₁, W')) (e₂ : Γ(M₂, W')),
      x ∈ W' ∧ IsGenerator M₁ e₁ ∧ IsGenerator M₂ e₂ := by
  obtain ⟨U₁, hx₁, e₁, he₁⟩ := hM₁.exists_isGenerator x
  obtain ⟨U₂, hx₂, e₂, he₂⟩ := hM₂.exists_isGenerator x
  exact ⟨W ⊓ (U₁ ⊓ U₂), inf_le_left, M₁.res (inf_le_right.trans inf_le_left) e₁,
    M₂.res (inf_le_right.trans inf_le_right) e₂, ⟨hx, hx₁, hx₂⟩, he₁.res _, he₂.res _⟩

include hβ hM₁ hM₂ in
/-- Near each point a section of the target is one product. -/
theorem exists_local {W : X.Opens} (l : Γ(M, W)) {x : X} (hx : x ∈ W) :
    ∃ (W' : X.Opens) (h : W' ≤ W) (s : Γ(M₁, W')) (t : Γ(M₂, W')),
      x ∈ W' ∧ M.res h l = β W' s t := by
  obtain ⟨W', h, e₁, e₂, hx', he₁, he₂⟩ := exists_generators hM₁ hM₂ hx
  obtain ⟨r, hr⟩ := (hβ.isGenerator he₁ he₂ W' le_rfl).2 (M.res h l)
  refine ⟨W', h, r • e₁, e₂, hx', ?_⟩
  rw [hβ.smul_left, ← hr]
  dsimp only
  rw [res_self]

include hβ hM₁ hM₂ in
/-- A balanced family takes equal values at equal products. -/
theorem apply_eq_of_eq {V₀ : X.Opens}
    {F : ∀ W : X.Opens, W ≤ V₀ → Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(N, W)} (hF : IsBalancedFamily F)
    {W : X.Opens} (hW : W ≤ V₀) {s s' : Γ(M₁, W)} {t t' : Γ(M₂, W)}
    (h : β W s t = β W s' t') : F W hW s t = F W hW s' t' := by
  choose W' hle e₁ e₂ hxW he₁ he₂ using fun x : W => exists_generators hM₁ hM₂ x.2
  refine eq_of_forall_res_eq W' hle (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) fun x => ?_
  rw [hF.res, hF.res]
  have h' := congrArg (M.res (hle x)) h
  rw [hβ.res, hβ.res] at h'
  obtain ⟨a, ha⟩ := (he₁ x (W' x) le_rfl).2 (M₁.res (hle x) s)
  obtain ⟨a', ha'⟩ := (he₁ x (W' x) le_rfl).2 (M₁.res (hle x) s')
  obtain ⟨b, hb⟩ := (he₂ x (W' x) le_rfl).2 (M₂.res (hle x) t)
  obtain ⟨b', hb'⟩ := (he₂ x (W' x) le_rfl).2 (M₂.res (hle x) t')
  simp only [res_self] at ha ha' hb hb'
  rw [← ha, ← ha', ← hb, ← hb'] at h' ⊢
  simp only [hβ.smul_left, hβ.smul_right, smul_smul] at h'
  have hab : b * a = b' * a' := by
    refine (hβ.isGenerator (he₁ x) (he₂ x) (W' x) le_rfl).1 ?_
    dsimp only
    rw [res_self, mul_comm b, mul_comm b']
    exact h'
  rw [← hF.balanced, ← hF.balanced, smul_smul, smul_smul, hab]

include hβ hM₁ hM₂ in
/-- Natural additive families agreeing on products are equal. -/
theorem ext {V₀ : X.Opens} {E E' : ∀ W : X.Opens, W ≤ V₀ → Γ(M, W) →+ Γ(N, W)}
    (hE : ∀ {W W' : X.Opens} (hW : W ≤ V₀) (h : W' ≤ W) (l : Γ(M, W)),
      N.res h (E W hW l) = E W' (h.trans hW) (M.res h l))
    (hE' : ∀ {W W' : X.Opens} (hW : W ≤ V₀) (h : W' ≤ W) (l : Γ(M, W)),
      N.res h (E' W hW l) = E' W' (h.trans hW) (M.res h l))
    (heq : ∀ (W : X.Opens) (hW : W ≤ V₀) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      E W hW (β W s t) = E' W hW (β W s t))
    (W : X.Opens) (hW : W ≤ V₀) (l : Γ(M, W)) : E W hW l = E' W hW l := by
  choose W' h s t hxW hl using fun x : W => hβ.exists_local hM₁ hM₂ l x.2
  refine eq_of_forall_res_eq W' h (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) fun x => ?_
  rw [hE, hE', hl, heq]

include hβ hM₁ hM₂ in
/-- A balanced family factors through the pairing. -/
theorem exists_extension {V₀ : X.Opens}
    {F : ∀ W : X.Opens, W ≤ V₀ → Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(N, W)} (hF : IsBalancedFamily F) :
    ∃ E : ∀ W : X.Opens, W ≤ V₀ → Γ(M, W) →+ Γ(N, W),
      (∀ {W W' : X.Opens} (hW : W ≤ V₀) (h : W' ≤ W) (l : Γ(M, W)),
        N.res h (E W hW l) = E W' (h.trans hW) (M.res h l)) ∧
      ∀ (W : X.Opens) (hW : W ≤ V₀) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
        E W hW (β W s t) = F W hW s t := by
  -- `IsValue W hW l v`: the value at `l` is `v`, read on local products
  let IsValue : ∀ W : X.Opens, W ≤ V₀ → Γ(M, W) → Γ(N, W) → Prop := fun W hW l v =>
    ∀ (W' : X.Opens) (h : W' ≤ W) (s : Γ(M₁, W')) (t : Γ(M₂, W')),
      M.res h l = β W' s t → N.res h v = F W' (h.trans hW) s t
  have hex : ∀ W hW l, ∃ v, IsValue W hW l v := by
    intro W hW l
    choose U hU s t hxU hl using fun x : W => hβ.exists_local hM₁ hM₂ l x.2
    have hcov : W ≤ ⨆ x : W, U x := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩
    obtain ⟨v, hv, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩ U W
      (fun x => homOfLE (hU x)) hcov (fun x => F (U x) ((hU x).trans hW) (s x) (t x))
      fun x y => by
        change N.res inf_le_left (F _ _ (s x) (t x)) = N.res inf_le_right (F _ _ (s y) (t y))
        rw [hF.res, hF.res]
        refine hβ.apply_eq_of_eq hM₁ hM₂ hF _ ?_
        rw [← hβ.res, ← hβ.res, ← hl, ← hl, res_res, res_res]
    refine ⟨v, fun W' h s' t' h' => ?_⟩
    refine eq_of_forall_res_eq (fun x : W => W' ⊓ U x) (fun x => inf_le_left)
      (fun z hz => Opens.mem_iSup.2 ⟨⟨z, h hz⟩, hz, hxU _⟩) fun x => ?_
    rw [res_res, hF.res, ← res_res (hU x) (inf_le_right : W' ⊓ U x ≤ U x) v,
      show N.res (hU x) v = F (U x) ((hU x).trans hW) (s x) (t x) from hv x, hF.res]
    refine hβ.apply_eq_of_eq hM₁ hM₂ hF _ ?_
    rw [← hβ.res, ← hβ.res, ← hl, ← h', res_res, res_res]
  choose E hE using hex
  have huniq : ∀ W hW l v, IsValue W hW l v → v = E W hW l := by
    intro W hW l v hv
    choose U hU s t hxU hl using fun x : W => hβ.exists_local hM₁ hM₂ l x.2
    refine eq_of_forall_res_eq U hU (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) fun x => ?_
    rw [hv _ _ _ _ (hl x), hE _ _ _ _ _ _ _ (hl x)]
  have hadd : ∀ W hW l l', E W hW (l + l') = E W hW l + E W hW l' := by
    intro W hW l l'
    choose U hU e₁ e₂ hxU he₁ he₂ using fun x : W => exists_generators hM₁ hM₂ x.2
    refine eq_of_forall_res_eq U hU (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) fun x => ?_
    have hg := hβ.isGenerator (he₁ x) (he₂ x)
    obtain ⟨a, ha⟩ := (hg (U x) le_rfl).2 (M.res (hU x) l)
    obtain ⟨b, hb⟩ := (hg (U x) le_rfl).2 (M.res (hU x) l')
    simp only [res_self, ← hβ.smul_left] at ha hb
    rw [res_add, hE _ _ _ _ _ _ _ ha.symm, hE _ _ _ _ _ _ _ hb.symm]
    refine (hE W hW (l + l') (U x) (hU x) (a • e₁ x + b • e₁ x) (e₂ x) ?_).trans ?_
    · rw [res_add, ← ha, ← hb, map_add]
      rfl
    · rw [map_add]
      rfl
  refine ⟨fun W hW => AddMonoidHom.mk' (E W hW) (hadd W hW), fun {W W'} hW h l => ?_,
    fun W hW s t => ?_⟩
  · exact huniq W' _ _ _ fun W'' h' s t ht => by
      rw [res_res]
      exact hE W hW l W'' (h'.trans h) s t (by rw [← ht, res_res])
  · refine (huniq W hW _ _ fun W' h s' t' h' => ?_).symm
    rw [hF.res]
    exact hβ.apply_eq_of_eq hM₁ hM₂ hF _ (by rw [← hβ.res, h'])

include hβ hM₁ hM₂ in
/-- A bilinear family gives a map of modules. -/
theorem exists_hom {F : ∀ W : X.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(N, W)}
    (hres : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      N.res h (F W s t) = F W' (M₁.res h s) (M₂.res h t))
    (hl : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      F W (r • s) t = r • F W s t)
    (hr : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      F W s (r • t) = r • F W s t) :
    ∃ φ : M ⟶ N, ∀ (W : X.Opens) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      φ.app W (β W s t) = F W s t := by
  obtain ⟨E, hE, hEβ⟩ := hβ.exists_extension hM₁ hM₂ (V₀ := ⊤) (F := fun W _ => F W)
    ⟨fun _ h s t => hres h s t, fun _ r s t => by rw [hl, hr]⟩
  have hlin : ∀ (W : X.Opens) (r : Γ(X, W)) (l : Γ(M, W)),
      E W le_top (r • l) = r • E W le_top l := by
    intro W r l
    choose U hU s t hxU hl' using fun x : W => hβ.exists_local hM₁ hM₂ l x.2
    refine eq_of_forall_res_eq U hU (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) fun x => ?_
    rw [hE, res_smul, res_smul, hE, hl', ← hβ.smul_left, hEβ, hEβ, hl]
  exact ⟨⟨{
    app := fun W => ModuleCat.ofHom (X := M.val.obj W) (Y := N.val.obj W)
      { toFun := fun l : Γ(M, W.unop) => E W.unop le_top l
        map_add' := map_add (E W.unop le_top)
        map_smul' := fun r l => hlin W.unop r l }
    naturality := fun {W W'} i => ModuleCat.hom_ext <| LinearMap.ext fun (l : Γ(M, W.unop)) =>
      (hE le_top i.unop.le l).symm }⟩, fun W s t => hEβ W le_top s t⟩

include hβ hM₁ hM₂ in
/-- Pairings associate: `(s ⊗ t) ⊗ u` is a pairing of `s` with `t ⊗ u`. -/
theorem exists_assoc {N₁ N₁₂ : X.Modules} {α : ∀ W : X.Opens, Γ(N₁, W) →+ Γ(M₁, W) →+ Γ(N₁₂, W)}
    (hα : IsGeneratorPairing α) {δ : ∀ W : X.Opens, Γ(N₁₂, W) →+ Γ(M₂, W) →+ Γ(N, W)}
    (hδ : IsGeneratorPairing δ) :
    ∃ ε : ∀ W : X.Opens, Γ(N₁, W) →+ Γ(M, W) →+ Γ(N, W), IsGeneratorPairing ε ∧
      ∀ (W : X.Opens) (s : Γ(N₁, W)) (t : Γ(M₁, W)) (u : Γ(M₂, W)),
        ε W s (β W t u) = δ W (α W s t) u := by
  -- for `s` over `W`, the family `t ⊗ u ↦ (s ⊗ t) ⊗ u` below `W`
  let F : ∀ (W : X.Opens) (_ : Γ(N₁, W)) (W' : X.Opens), W' ≤ W →
      Γ(M₁, W') →+ Γ(M₂, W') →+ Γ(N, W') := fun W s W' i =>
    (δ W').comp (α W' (N₁.res i s))
  have hF : ∀ W s, IsBalancedFamily (F W s) := fun W s =>
    ⟨fun {W' W''} i j t u => by
      change N.res j (δ W' (α W' (N₁.res i s) t) u) = δ W'' (α W'' (N₁.res _ s) _) _
      rw [hδ.res, hα.res, res_res],
    fun {W'} i r t u => by
      change δ W' (α W' _ (r • t)) u = δ W' (α W' _ t) (r • u)
      rw [hα.smul_right, hδ.smul_left, hδ.smul_right]⟩
  choose E hEres hEβ using fun W s => hβ.exists_extension hM₁ hM₂ (hF W s)
  have hEβ' : ∀ W s W' (i : W' ≤ W) t u,
      E W s W' i (β W' t u) = δ W' (α W' (N₁.res i s) t) u := hEβ
  let ε : ∀ W : X.Opens, Γ(N₁, W) →+ Γ(M, W) →+ Γ(N, W) := fun W =>
    AddMonoidHom.mk' (fun s => E W s W le_rfl) fun s s' => AddMonoidHom.ext fun l =>
      hβ.ext hM₁ hM₂ (E := E W (s + s')) (E' := fun W' i => E W s W' i + E W s' W' i)
        (fun i j l => hEres W _ i j l)
        (fun i j l => by simp only [AddMonoidHom.add_apply, res_add, hEres])
        (fun W' i t u => by simp only [AddMonoidHom.add_apply, hEβ', map_add]) W le_rfl l
  have hεβ : ∀ W s t u, ε W s (β W t u) = δ W (α W s t) u := fun W s t u =>
    (hEβ' W s W le_rfl t u).trans (by rw [res_self])
  have hres : ∀ {W W' : X.Opens} (i : W' ≤ W) s l,
      N.res i (ε W s l) = ε W' (N₁.res i s) (M.res i l) := fun {W W'} i s l => by
    refine (hEres W s le_rfl i l).trans ?_
    exact hβ.ext hM₁ hM₂ (E := fun W'' j => E W s W'' (j.trans i)) (E' := E W' (N₁.res i s))
      (fun _ j l => hEres W s _ j l) (fun _ j l => hEres _ _ _ j l)
      (fun W'' j t u => by rw [hEβ', hEβ', res_res]) W' le_rfl _
  have hloc : ∀ (W : X.Opens) (l : Γ(M, W)) (a b : Γ(N, W)),
      (∀ (W' : X.Opens) (i : W' ≤ W) t u, M.res i l = β W' t u → N.res i a = N.res i b) →
        a = b := fun W l a b h => by
    choose W' i t u hxW' ht using fun x : W => hβ.exists_local hM₁ hM₂ l x.2
    exact eq_of_forall_res_eq W' i (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW' _⟩) fun x =>
      h _ (i x) _ _ (ht x)
  refine ⟨ε, ⟨hres, fun W r s l => hloc W l _ _ fun W' i t u ht => ?_,
    fun W r s l => hloc W l _ _ fun W' i t u ht => ?_, fun {W s l} hs hl => ?_⟩, hεβ⟩
  · rw [res_smul, hres, hres, res_smul, ht, hεβ, hεβ, hα.smul_left, hδ.smul_left]
  · rw [res_smul, hres, hres, res_smul, ht, ← hβ.smul_left, hεβ, hεβ, hα.smul_right,
      hδ.smul_left]
  · refine isGenerator_of_forall_mem fun x hx => ?_
    obtain ⟨W', i, e₁, e₂, hxW', he₁, he₂⟩ := exists_generators hM₁ hM₂ hx
    obtain ⟨a, hl'⟩ := (hβ.isGenerator he₁ he₂ W' le_rfl).2 (M.res i l)
    simp only [res_self] at hl'
    refine ⟨W', i, hxW', fun V hV => ?_⟩
    -- `a` is invertible on `W'` as both sides of `l = a (e₁ ⊗ e₂)` generate
    have hmul : Function.Bijective fun r : Γ(X, V) => r * X.presheaf.map (homOfLE hV).op a := by
      refine (Function.Bijective.of_comp_iff' (hβ.isGenerator he₁ he₂ V hV) _).1 ?_
      convert hl.res i V hV using 1
      funext r
      simp only [Function.comp_apply, ← hl', res_smul, smul_smul]
    convert (hδ.isGenerator (hα.isGenerator (hs.res i) he₁) he₂ V hV).comp hmul using 1
    funext r
    simp only [Function.comp_apply]
    rw [hres, ← hl', ← hβ.smul_left, hεβ, hα.smul_right, hδ.smul_left, res_smul, smul_smul]

end IsGeneratorPairing

/-- The products of sections in the tensor product of invertible modules form a pairing. -/
theorem isGeneratorPairing_tmul (M₁ M₂ : X.Modules) :
    IsGeneratorPairing (M := Scheme.Modules.tensorObj M₁ M₂) fun W =>
      AddMonoidHom.mk' (fun s : Γ(M₁, W) =>
          AddMonoidHom.mk' (fun t : Γ(M₂, W) => tmul s t) (tmul_add_right s))
        fun s s' => AddMonoidHom.ext fun t => add_tmul_left s s' t where
  res h s t := res_tmul h s t
  smul_left _ r s t := smul_tmul_left r s t
  smul_right _ r s t := tmul_smul_right r s t
  isGenerator {W s t} hs ht := by
    intro V hV
    have h := ((hs.isFrame.tmul ht.isFrame).reindex
      (Equiv.prodUnique (Fin 1) (Fin 1)).symm).congr_unique
    convert ((h V hV).comp (Equiv.funUnique (Fin 1) Γ(X, V)).symm.bijective) using 1
    funext r
    simp [ClassicalLanglands.CurveBridge.frameMap]

end AlgebraicGeometry.Scheme.Modules

end
