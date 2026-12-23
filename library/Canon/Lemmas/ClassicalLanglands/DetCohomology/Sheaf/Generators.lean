import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# Isomorphisms from compatible generators

Two modules with free generators on the members of one cover, related on overlaps by the same
functions, are isomorphic by a unique isomorphism matching the generators.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.hom_ext_of_generators`.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_iso_of_generators`.
-/

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M N : Y.Modules} {ι : Type v} {V : ι → Y.Opens}
  {e : ∀ i, Γ(M, V i)} {e' : ∀ i, Γ(N, V i)}

/-- Sections of a module agreeing near every point are equal. -/
theorem eq_of_nhds_res_eq {U : Y.Opens} {a b : Γ(M, U)}
    (h : ∀ x ∈ U, ∃ (W : Y.Opens) (hW : W ≤ U), x ∈ W ∧ M.res hW a = M.res hW b) : a = b := by
  choose W hW hxW hab using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun x : U => W x.1 x.2) U
    (fun x => homOfLE (hW x.1 x.2))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩) a b fun x => hab x.1 x.2

/-- Maps out of a module with generators on a cover are determined by their values on these. -/
theorem hom_ext_of_generators (hcov : ⨆ i, V i = ⊤) (he : ∀ i, IsGenerator M (e i))
    {φ ψ : M ⟶ N} (h : ∀ i, φ.app (V i) (e i) = ψ.app (V i) (e i)) : φ = ψ := by
  ext U z
  refine eq_of_nhds_res_eq fun x hx => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (trivial : x ∈ (⊤ : Y.Opens)))
  refine ⟨U ⊓ V i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  obtain ⟨r, hr⟩ := (he i _ (inf_le_right : U ⊓ V i ≤ V i)).2 (M.res inf_le_left z)
  dsimp only at hr
  rw [res_app, res_app, ← hr, Hom.app_smul, Hom.app_smul, ← res_app, ← res_app, h i]

variable (e e') in
/-- The functions relating the generators of `M` near a point also relate those of `N`. -/
def RelatedAlike : Prop :=
  ∀ (i j : ι), ∀ x ∈ V i ⊓ V j, ∃ (W : Y.Opens) (h : W ≤ V i ⊓ V j) (c : Γ(Y, W)), x ∈ W ∧
    M.res (h.trans inf_le_left) (e i) = c • M.res (h.trans inf_le_right) (e j) ∧
    N.res (h.trans inf_le_left) (e' i) = c • N.res (h.trans inf_le_right) (e' j)

/-- A module with generators on a cover maps to every module with sections related alike. -/
theorem exists_hom_of_generators (hcov : ⨆ i, V i = ⊤) (he : ∀ i, IsGenerator M (e i))
    (h : RelatedAlike e e') : ∃ φ : M ⟶ N, ∀ i, φ.app (V i) (e i) = e' i := by
  let P : ∀ U : Y.Opens, Γ(M, U) → Γ(N, U) → Prop := fun U z η =>
    ∀ i (W : Y.Opens) (hU : W ≤ U) (hi : W ≤ V i) (r : Γ(Y, W)),
      M.res hU z = r • M.res hi (e i) → N.res hU η = r • N.res hi (e' i)
  have coh : ∀ i j (W : Y.Opens) (hi : W ≤ V i) (hj : W ≤ V j) (r s : Γ(Y, W)),
      r • M.res hi (e i) = s • M.res hj (e j) → r • N.res hi (e' i) = s • N.res hj (e' j) := by
    intro i j W hi hj r s hrs
    refine eq_of_nhds_res_eq fun x hx => ?_
    obtain ⟨W', hW', c, hxW', hc, hc'⟩ := h i j x ⟨hi hx, hj hx⟩
    refine ⟨W ⊓ W', inf_le_left, ⟨hx, hxW'⟩, ?_⟩
    let c' := Y.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op c
    replace hc := congrArg (M.res (inf_le_right : W ⊓ W' ≤ W')) hc
    replace hc' := congrArg (N.res (inf_le_right : W ⊓ W' ≤ W')) hc'
    simp only [res_smul, res_res] at hc hc'
    have hrs' := congrArg (M.res (inf_le_left : W ⊓ W' ≤ W)) hrs
    simp only [res_smul, res_res] at hrs'
    rw [hc, smul_smul] at hrs'
    have := (he j _ (inf_le_left.trans hj)).1 hrs'
    simp only [res_smul, res_res]
    rw [hc', smul_smul, this]
  have glue : ∀ U z, ∃! η, P U z η := by
    intro U z
    choose r hr using fun i => (he i (U ⊓ V i) inf_le_right).2 (M.res inf_le_left z)
    have hmem : ∀ x ∈ U, ∃ i, x ∈ V i := fun x _ =>
      Opens.mem_iSup.1 (hcov.ge (trivial : x ∈ (⊤ : Y.Opens)))
    choose idx hidx using hmem
    obtain ⟨η, hη, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
      (fun x : U => U ⊓ V (idx x.1 x.2)) U (fun x => homOfLE inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hidx x hx⟩)
      (fun x => r (idx x.1 x.2) • N.res inf_le_right (e' (idx x.1 x.2))) (fun p q => by
        refine (res_smul _ _ _).trans ?_
        refine Eq.trans ?_ (res_smul _ _ _).symm
        rw [res_res, res_res]
        refine coh _ _ _ _ _ _ _ ?_
        have hp := congrArg (M.res (inf_le_left :
          (U ⊓ V (idx p.1 p.2)) ⊓ (U ⊓ V (idx q.1 q.2)) ≤ _)) (hr (idx p.1 p.2))
        have hq := congrArg (M.res (inf_le_right :
          (U ⊓ V (idx p.1 p.2)) ⊓ (U ⊓ V (idx q.1 q.2)) ≤ _)) (hr (idx q.1 q.2))
        simp only [res_smul, res_res] at hp hq
        exact hp.trans hq.symm)
    refine ⟨η, fun i W hU hi s hs => eq_of_nhds_res_eq fun x hx => ?_, fun η' hη' => ?_⟩
    · let j := idx x (hU hx)
      refine ⟨W ⊓ V j, inf_le_left, ⟨hx, hidx x (hU hx)⟩, ?_⟩
      have hle : W ⊓ V j ≤ U ⊓ V j := inf_le_inf_right _ hU
      have hs' := congrArg (M.res (inf_le_left : W ⊓ V j ≤ W)) hs
      have hj := congrArg (M.res hle) (hr j)
      have hη' := congrArg (N.res hle) (hη ⟨x, hU hx⟩)
      change N.res hle (N.res inf_le_left η) = _ at hη'
      simp only [res_smul, res_res] at hs' hj hη' ⊢
      rw [hη']
      exact coh _ _ _ _ _ _ _ (hj.trans hs')
    · refine eq_of_nhds_res_eq fun x hx => ⟨U ⊓ V (idx x hx), inf_le_left, ⟨hx, hidx x hx⟩, ?_⟩
      exact (hη' _ _ inf_le_left inf_le_right _ (hr _).symm).trans (hη ⟨x, hx⟩).symm
  choose F hF hFu using glue
  have hnat : ∀ (U U' : Y.Opens) (hle : U' ≤ U) (z : Γ(M, U)),
      F U' (M.res hle z) = N.res hle (F U z) := fun U U' hle z =>
    (hFu U' _ _ fun i W hU hi r hr => by
      rw [res_res]
      refine hF U z i W (hU.trans hle) hi r ?_
      rwa [res_res] at hr).symm
  have hadd : ∀ (U : Y.Opens) (z z' : Γ(M, U)), F U (z + z') = F U z + F U z' := fun U z z' =>
    (hFu U _ _ fun i W hU hi r hr => by
      obtain ⟨a, ha⟩ := (he i W hi).2 (M.res hU z)
      obtain ⟨b, hb⟩ := (he i W hi).2 (M.res hU z')
      have : r = a + b := (he i W hi).1 (by
        dsimp only at ha hb ⊢
        rw [← hr, add_smul, ha, hb]
        exact map_add (M.presheaf.map (homOfLE hU).op).hom z z')
      subst this
      rw [add_smul, ← hF U z i W hU hi a ha.symm, ← hF U z' i W hU hi b hb.symm]
      exact map_add (N.presheaf.map (homOfLE hU).op).hom _ _).symm
  have hsmul : ∀ (U : Y.Opens) (a : Γ(Y, U)) (z : Γ(M, U)), F U (a • z) = a • F U z :=
    fun U a z => (hFu U _ _ fun i W hU hi r hr => by
      obtain ⟨b, hb⟩ := (he i W hi).2 (M.res hU z)
      dsimp only at hb
      rw [res_smul, ← hb, smul_smul] at hr
      rw [res_smul, hF U z i W hU hi b hb.symm, smul_smul, (he i W hi).1 hr]).symm
  let Fhom : M.presheaf ⟶ N.presheaf :=
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (F U.unop) (hadd U.unop))
      naturality := fun U U' g => by
        ext z
        exact hnat U.unop U'.unop g.unop.le z }
  refine ⟨⟨_root_.PresheafOfModules.homMk Fhom fun U a z => hsmul U.unop a z⟩, fun i => ?_⟩
  have := hF (V i) (e i) i (V i) le_rfl le_rfl 1 (one_smul _ _).symm
  rwa [one_smul, res_self, res_self] at this

/-- Modules with generators on one cover that are related alike are isomorphic by a unique
isomorphism matching the generators. -/
theorem existsUnique_iso_of_generators (hcov : ⨆ i, V i = ⊤) (he : ∀ i, IsGenerator M (e i))
    (he' : ∀ i, IsGenerator N (e' i)) (h : RelatedAlike e e') :
    ∃! φ : M ≅ N, ∀ i, φ.hom.app (V i) (e i) = e' i := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_generators hcov he h
  obtain ⟨ψ, hψ⟩ := exists_hom_of_generators (M := N) (N := M) (e := e') (e' := e) hcov he'
    fun i j x hx => by
      obtain ⟨W, hW, c, hxW, hc, hc'⟩ := h i j x hx
      exact ⟨W, hW, c, hxW, hc', hc⟩
  refine ⟨⟨φ, ψ, hom_ext_of_generators hcov he fun i => ?_,
    hom_ext_of_generators hcov he' fun i => ?_⟩, hφ, fun χ hχ => Iso.ext
      (hom_ext_of_generators hcov he fun i => (hχ i).trans (hφ i).symm)⟩
  · change ψ.app (V i) (φ.app (V i) (e i)) = e i
    rw [hφ, hψ]
  · change φ.app (V i) (ψ.app (V i) (e' i)) = e' i
    rw [hψ, hφ]

end AlgebraicGeometry.Scheme.Modules
