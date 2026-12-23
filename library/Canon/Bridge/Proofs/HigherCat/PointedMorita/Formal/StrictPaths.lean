import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictGluing

/-!
# Paths of families

The natural families with a path at the identity operator are closed under the operations of the
calculus of families; the faces of a cover of a family can be moved along paths which agree on
the common face, and the two ends of a family of length one along any two paths.

## Main definitions and results

* `HigherCat.PointedMorita.WeakCalculus.FamilyHom.IsPath`: the paths of families.
* `HigherCat.PointedMorita.WeakCalculus.FamilyHom.exists_move_of_cover`: moving the faces of a
  cover.
* `HigherCat.PointedMorita.WeakCalculus.FamilyHom.exists_reframe`: moving the ends of an edge.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

variable {E : WeakCalculus.{u}} {m n : ℕ}

/-- A natural family with a path at the identity operator. -/
def FamilyHom.IsPath (f : FamilyHom E n) : Prop :=
  E.IsPath (f.app (𝟙 _))

namespace FamilyHom

/-- All components of a path of families are paths. -/
theorem IsPath.app {f : FamilyHom E n} (hf : f.IsPath) (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.IsPath (f.app θ) := by
  obtain ⟨h, k, e⟩ := f.commutes_app θ
  have hp := f.dom.isPath_cmp θ (𝟙 _)
  have hr := E.isPath_comp k (E.isPath_resM θ hf) (f.cod.isPath_cmp θ (𝟙 _))
  have k' : E.tgt (E.symmPath hp) = E.src (E.comp _ _ k) := by
    rw [tgt_symmPath, ← e, E.src_comp]
  have e' : f.app θ = E.comp (E.symmPath hp) (E.comp _ _ k) k' := by
    refine cancel_left hp (h := h) (h' := (src_symmPath hp).symm.trans (E.src_comp _ _ k').symm) ?_
    rw [e, ← E.assoc _ _ _ (src_symmPath hp).symm k', E.comp_congr (comp_symmPath hp _) rfl,
      E.one_comp']
  rw [e']
  exact E.isPath_comp k' (isPath_symmPath hp) hr

/-- Identities are paths. -/
theorem isPath_id (x : Family E n) : (FamilyHom.id x).IsPath :=
  E.isPath_one _

/-- Composites of paths are paths. -/
theorem IsPath.comp {f g : FamilyHom E n} (hf : f.IsPath) (hg : g.IsPath) (h : f.cod = g.dom) :
    (f.comp g h).IsPath :=
  E.isPath_comp _ hf hg

/-- Restrictions of paths are paths. -/
theorem IsPath.restrict {f : FamilyHom E n} (hf : f.IsPath) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (f.restrict θ).IsPath :=
  hf.app _

/-- Tensor products of paths are paths. -/
theorem IsPath.tensor {f g : FamilyHom E n} (hf : f.IsPath) (hg : g.IsPath) :
    (f.tensor g).IsPath :=
  E.isPath_tenM hf hg

/-- The natural family of a path is a path. -/
theorem isPath_of {f : E.Mor n} (hf : E.IsPath f) : (FamilyHom.of f).IsPath :=
  E.isPath_resM _ hf

/-- Paths are invertible. -/
theorem IsPath.isIso {f : FamilyHom E n} (hf : f.IsPath) : E.families.IsIso f :=
  (families_isIso_iff E f).2 (isIso_of_isPath hf)

/-- A path has an inverse path. -/
theorem IsPath.exists_symm {f : FamilyHom E n} (hf : f.IsPath) :
    ∃ (g : FamilyHom E n) (h : f.cod = g.dom) (h' : g.cod = f.dom), g.IsPath ∧
      f.comp g h = FamilyHom.id f.dom ∧ g.comp f h' = FamilyHom.id f.cod := by
  obtain ⟨g, hd, hc, hg⟩ := exists_of_app_id f.cod f.dom (E.symmPath hf)
    ((src_symmPath hf).trans (f.tgt_app _)) ((tgt_symmPath hf).trans (f.src_app _))
  refine ⟨g, hd.symm, hc, ?_, ext_id rfl hc ?_, ext_id hd rfl ?_⟩
  · rw [FamilyHom.IsPath, hg]
    exact isPath_symmPath hf
  · exact ((E.comp_congr rfl hg _).trans (comp_symmPath hf _)).trans
      (congrArg E.one (f.src_app _))
  · exact ((E.comp_congr hg rfl _).trans (symmPath_comp hf _)).trans
      (congrArg E.one (f.tgt_app _))

/-- The vertices of an edge are distinct. -/
theorem comp_vtx_zero_ne (f g : ⦋m⦌ ⟶ ⦋0⦌) :
    f ≫ vtx (m := 0) (n := 1) ![0] ≠ g ≫ vtx (m := 0) (n := 1) ![1] := fun e => by
  have h := congrArg (fun k => (k.toOrderHom (0 : Fin (m + 1)) : ℕ)) e
  simp only [comp_val] at h
  rw [Subsingleton.elim (α := Fin 1) (f.toOrderHom 0) 0,
    Subsingleton.elim (α := Fin 1) (g.toOrderHom 0) 0] at h
  revert h
  decide

/-- The faces of a family along two injective operators can be moved along two paths which agree
where the operators meet. -/
theorem exists_move {a b : ℕ} (x : Family E n) (θ : ⦋a⦌ ⟶ ⦋n⦌) (φ : ⦋b⦌ ⟶ ⦋n⦌)
    (hθ : ∀ {l : ℕ} (f g : ⦋l⦌ ⟶ ⦋a⦌), f ≫ θ = g ≫ θ → f = g)
    (hφ : ∀ {l : ℕ} (f g : ⦋l⦌ ⟶ ⦋b⦌), f ≫ φ = g ≫ φ → f = g)
    (p : FamilyHom E a) (q : FamilyHom E b) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.dom = x.restrict θ) (hd' : q.dom = x.restrict φ)
    (hpq : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌) (g : ⦋l⦌ ⟶ ⦋b⦌), f ≫ θ = g ≫ φ → p.app f = q.app g) :
    ∃ k : FamilyHom E n, k.IsPath ∧ k.dom = x ∧ k.restrict θ = p ∧ k.restrict φ = q := by
  have hA : ∀ {c l : ℕ} (r : FamilyHom E c) (v : ⦋c⦌ ⟶ ⦋n⦌), r.dom = x.restrict v →
      ∀ f : ⦋l⦌ ⟶ ⦋c⦌, E.tgt (x.cmp (f ≫ v) (𝟙 _)) = E.src (r.app f) := by
    intro c l r v hd f
    rw [x.tgt_cmp, r.src_app, hd, Category.comp_id]
    rfl
  have hex : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), ∃ (u : E.Mor l) (t : E.Mor l)
      (h : E.tgt (x.cmp ω (𝟙 _)) = E.src t), E.IsPath t ∧ u = E.comp _ t h ∧
      (∀ f, f ≫ θ = ω → t = p.app f) ∧ (∀ g, g ≫ φ = ω → t = q.app g) := fun {l} ω => by
    by_cases h₀ : ∃ f, f ≫ θ = ω
    · obtain ⟨f, rfl⟩ := h₀
      exact ⟨_, _, hA p θ hd f, hp.app f, rfl, fun g e => congrArg p.app (hθ f g e.symm),
        fun g e => hpq f g e.symm⟩
    by_cases h₁ : ∃ g, g ≫ φ = ω
    · obtain ⟨g, rfl⟩ := h₁
      exact ⟨_, _, hA q φ hd' g, hq.app g, rfl, fun f e => (h₀ ⟨f, e⟩).elim,
        fun g' e => congrArg q.app (hφ g g' e.symm)⟩
    exact ⟨_, E.one (x.pt ω), (x.tgt_cmp _ _).trans ((congrArg x.pt (Category.comp_id ω)).trans
      (E.src_one _).symm), E.isPath_one _, rfl, fun f e => (h₀ ⟨f, e⟩).elim,
        fun g e => (h₁ ⟨g, e⟩).elim⟩
  let u {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌) : E.Mor l := (hex ω).choose
  have hu : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), E.IsPath (u ω) := fun ω => by
    obtain ⟨t, h, ht, e, -⟩ := (hex ω).choose_spec
    exact (e ▸ E.isPath_comp h (x.isPath_cmp _ _) ht :)
  have huz : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), E.src (u ω) = E.res ω (x.pt (𝟙 _)) := fun ω => by
    obtain ⟨t, h, -, e, -⟩ := (hex ω).choose_spec
    exact (congrArg E.src e).trans ((E.src_comp _ _ h).trans (x.src_cmp _ _))
  obtain ⟨k, hkd, hkc, hk⟩ := exists_of_app_id x (Family.ofPaths (x.pt (𝟙 _)) u hu huz)
    (u (𝟙 _)) ((huz _).trans (E.res_id _)) rfl
  have side : ∀ {c : ℕ} (r : FamilyHom E c) (v : ⦋c⦌ ⟶ ⦋n⦌) (hd : r.dom = x.restrict v),
      (∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋c⦌), u (f ≫ v) = E.comp _ (r.app f) (hA r v hd f)) →
        k.restrict v = r := by
    intro c r v hd hr
    refine ext_id ((congrArg (·.restrict v) hkd).trans hd.symm) ?_ ?_
    · change k.cod.restrict v = r.cod
      rw [hkc]
      refine Family.ext (funext fun l => funext fun f => ?_)
        (funext fun l' => funext fun l => funext fun ψ => funext fun f => ?_)
      · change E.tgt (u (f ≫ v)) = _
        rw [hr, E.tgt_comp, r.tgt_app]
      · have k₀ : E.tgt (E.resM ψ (u (f ≫ v))) = E.src (r.cod.cmp ψ f) := by
          rw [hr, E.tgt_resM, E.tgt_comp, r.tgt_app, r.cod.src_cmp]
        refine Family.eq_ofPaths_cmp _ u hu huz ψ (f ≫ v) k₀ ?_
        obtain ⟨n₁, n₂, en⟩ := r.natural ψ f
        have hx := x.cmp_comp ψ (f ≫ v) (𝟙 _)
        simp only [Category.comp_id] at hx
        have hd' : r.dom.cmp ψ f = x.cmp ψ (f ≫ v) := by rw [hd]; rfl
        rw [E.comp_congr ((congrArg _ (hr f)).trans (E.resM_comp _ _ _ _)) rfl,
          E.assoc _ _ _ _ n₂, E.comp_congr rfl en.symm, E.comp_congr rfl (E.comp_congr hd' rfl n₁),
          ← E.assoc _ _ _ (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
            (hd' ▸ n₁), E.comp_congr hx rfl]
        exact (hr (ψ ≫ f)).symm
    · change k.app (𝟙 _ ≫ v) = r.app (𝟙 _)
      rw [Category.id_comp]
      obtain ⟨c₁, c₂, ec⟩ := k.commutes_app v
      have e' := hr (𝟙 ⦋c⦌)
      simp only [Category.id_comp] at e'
      have hy : ∀ h, E.comp (E.resM v (k.app (𝟙 _))) (k.cod.cmp v (𝟙 _)) h = u v := fun h => by
        rw [E.comp_congr (congrArg _ hk) rfl]
        have hv : E.tgt (E.resM v (u (𝟙 _))) = E.src (k.cod.cmp v (𝟙 _)) := by
          rw [← hk]
          exact h
        rw [hkc] at hv
        rw [E.comp_congr rfl (by rw [hkc])]
        change E.comp _ (E.comp _ (u (v ≫ 𝟙 _)) _) _ = _
        rw [← E.assoc _ _ _ (src_symmPath _).symm (by rw [tgt_symmPath, E.src_resM, huz, huz,
          E.res_res]), E.comp_congr (comp_symmPath _ _) rfl, E.one_comp']
        exact congrArg u (Category.comp_id v)
      have h₂ := hA r v hd (𝟙 _)
      rw [Category.id_comp] at h₂
      refine cancel_left (x.isPath_cmp v (𝟙 _)) (h := hkd ▸ c₁) (h' := h₂) ?_
      exact ((E.comp_congr (by rw [hkd]) rfl _).trans ec).trans ((hy _).trans e')
  refine ⟨k, ?_, hkd, side p θ hd fun f => ?_, side q φ hd' fun g => ?_⟩
  · rw [FamilyHom.IsPath, hk]
    exact hu _
  · obtain ⟨t, h, -, e, ep, -⟩ := (hex (f ≫ θ)).choose_spec
    exact e.trans (E.comp_congr rfl (ep f rfl) h)
  · obtain ⟨t, h, -, e, -, eq⟩ := (hex (g ≫ φ)).choose_spec
    exact e.trans (E.comp_congr rfl (eq g rfl) h)

/-- The faces of a cover can be moved along two paths which agree on the common face. -/
theorem exists_move_of_cover {a b c : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} (hC : IsCover θ φ γ δ) (x : Family E n) (p : FamilyHom E a)
    (q : FamilyHom E b) (hp : p.IsPath) (hq : q.IsPath) (hd : p.dom = x.restrict θ)
    (hd' : q.dom = x.restrict φ) (e : p.restrict γ = q.restrict δ) :
    ∃ k : FamilyHom E n, k.IsPath ∧ k.dom = x ∧ k.restrict θ = p ∧ k.restrict φ = q :=
  exists_move x θ φ (fun _ _ => hC.eq_of_comp_left) (fun _ _ => hC.eq_of_comp_right) p q hp hq
    hd hd' fun f g efg => by
      obtain ⟨ν, rfl, rfl⟩ := hC.exists_comp_eq f g efg
      exact congrArg (fun w : FamilyHom E c => w.app ν) e

/-- The ends of an edge can be moved along two paths. -/
theorem exists_reframe (x : Family E 1) (p₀ p₁ : FamilyHom E 0) (hp₀ : p₀.IsPath)
    (hp₁ : p₁.IsPath) (hd₀ : p₀.dom = x.restrict (vtx ![0]))
    (hd₁ : p₁.dom = x.restrict (vtx ![1])) :
    ∃ k : FamilyHom E 1, k.IsPath ∧ k.dom = x ∧ k.restrict (vtx ![0]) = p₀ ∧
      k.restrict (vtx ![1]) = p₁ :=
  exists_move x _ _ (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    p₀ p₁ hp₀ hp₁ hd₀ hd₁ fun f g e => (comp_vtx_zero_ne f g e).elim

end FamilyHom

end HigherCat.PointedMorita.WeakCalculus
