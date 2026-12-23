import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm

/-!
# Sections of quasi-isomorphic complexes of sheaves

## Main results

For a quasi-isomorphism of complexes of sheaves `K → I`:
* `ComplementaryLemmas.Hypercohomology.exists_res_eq_add`: locally a closed section of `I` comes from `K`,
  up to a differential.
* `ComplementaryLemmas.Hypercohomology.exists_diff_eq_res`: locally a closed section of `K` is a
  differential if its image is.
* `ComplementaryLemmas.Hypercohomology.exists_diff_eq_sectionsHom_eq`: in lowest degree a section of `I`
  comes from `K` if its differential does.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat TopCat.SheafComplex
  TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  {K I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (φ : K ⟶ I)

/-- A map of complexes of sheaves on sections. -/
def sectionsHom (i : ℤ) (V : Opens X) : sec K i V →ₗ[R] sec I i V := ((φ.f i).hom.app (op V)).hom

/-- A map of complexes commutes with restriction. -/
theorem res_sectionsHom {i : ℤ} {V W : Opens X} (h : V ≤ W) (s : sec K i W) :
    res I h (sectionsHom φ i W s) = sectionsHom φ i V (res K h s) :=
  (ConcreteCategory.congr_hom ((φ.f i).hom.naturality (homOfLE h).op) s).symm

/-- A map of complexes commutes with the differentials. -/
theorem diff_sectionsHom {i j : ℤ} {V : Opens X} (s : sec K i V) :
    diff I i j V (sectionsHom φ i V s) = sectionsHom φ j V (diff K i j V s) :=
  ConcreteCategory.congr_hom
    (congrArg (fun ψ : K.X i ⟶ I.X j => ψ.hom.app (op V)) (φ.comm i j)) s

/-- A quasi-isomorphism on the cycles of the stalks. -/
theorem stalk_cycles [QuasiIso φ] (x : X) (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    (∀ w, (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).d j k w = 0 →
      ∃ z y, (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d j k z = 0 ∧
        (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).d i j y =
          (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ).f j z - w) ∧
    (∀ z y, (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d j k z = 0 →
      (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).d i j y =
        (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ).f j z →
      ∃ t, (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d i j t = z) := by
  have h := (quasiIsoAt_iff_stalk φ j).1 inferInstance x
  rw [quasiIsoAt_iff' _ i j k (by simp; omega) (by simp; omega)] at h
  exact (ShortComplex.quasiIso_iff_forall_cycle _).1 h

/-- A map of complexes commutes with germs. -/
theorem stalk_map_germ {x : X} {i : ℤ} {V : Opens X} (hV : x ∈ V) (s : sec K i V) :
    (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ).f i
      ((K.X i).presheaf.germ V x hV s) = (I.X i).presheaf.germ V x hV (sectionsHom φ i V s) :=
  Presheaf.stalkFunctor_map_germ_apply V x hV (φ.f i).hom s

variable {φ} [QuasiIso φ]

/-- Locally every closed section of the target is the image of a closed section, up to a
differential. -/
theorem exists_res_eq_add {i j k : ℤ} (hi : i + 1 = j) (hk : j + 1 = k) {V : Opens X}
    {y : sec I j V} (hy : diff I j k V y = 0) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ (w : sec K j W) (t : sec I i W),
      diff K j k W w = 0 ∧ res I h y = sectionsHom φ j W w + diff I i j W t := by
  obtain ⟨z, t, hz, ht⟩ := (stalk_cycles φ x i j k hi hk).1 ((I.X j).presheaf.germ V x hx y)
    ((stalk_d_germ hx y).trans ((congrArg _ hy).trans (map_zero _)))
  obtain ⟨W₁, hW₁, w, rfl⟩ := exists_sec_germ_eq z
  obtain ⟨W₂, hW₂, t, rfl⟩ := exists_sec_germ_eq t
  rw [stalk_d_germ] at hz
  obtain ⟨U₁, hxU₁, h₁, h₁', hU₁⟩ := exists_res_eq (b := (0 : sec K k W₁)) (hV := hW₁) (hW := hW₁)
    (hz.trans (map_zero _).symm)
  rw [stalk_d_germ, stalk_map_germ] at ht
  let W := U₁ ⊓ W₂ ⊓ V
  have hxW : x ∈ W := ⟨⟨hxU₁, hW₂⟩, hx⟩
  have e : (I.X j).presheaf.germ W x hxW
      (res I (inf_le_left.trans inf_le_right) (diff I i j W₂ t)) =
      (I.X j).presheaf.germ W x hxW (res I ((inf_le_left.trans inf_le_left).trans h₁)
        (sectionsHom φ j W₁ w) - res I inf_le_right y) := by
    rw [map_sub, germ_res_sec _ _ _, germ_res_sec _ _ _, germ_res_sec _ _ _]
    exact ht
  obtain ⟨U, hxU, h, h', hU⟩ := exists_res_eq e
  refine ⟨U, h.trans inf_le_right, hxU,
    res K (h.trans ((inf_le_left.trans inf_le_left).trans h₁)) w,
    -res I (h.trans (inf_le_left.trans inf_le_right)) t, ?_, ?_⟩
  · have := congrArg (res K (h.trans (inf_le_left.trans inf_le_left))) hU₁
    rwa [res_res, res_res, map_zero, res_diff] at this
  · rw [map_sub, res_res, res_res, res_res, res_diff, res_sectionsHom] at hU
    rw [map_neg, hU]
    abel

/-- Locally a closed section of the source is a differential if its image is. -/
theorem exists_diff_eq_res {i j k : ℤ} (hi : i + 1 = j) (hk : j + 1 = k) {V : Opens X}
    {w : sec K j V} (hw : diff K j k V w = 0) {t : sec I i V}
    (h : diff I i j V t = sectionsHom φ j V w) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ f : sec K i W, diff K i j W f = res K h w := by
  obtain ⟨f, hf⟩ := (stalk_cycles φ x i j k hi hk).2 ((K.X j).presheaf.germ V x hx w)
    ((I.X i).presheaf.germ V x hx t)
    ((stalk_d_germ hx w).trans ((congrArg _ hw).trans (map_zero _)))
    (by rw [stalk_d_germ, stalk_map_germ, h])
  obtain ⟨W, hW, f, rfl⟩ := exists_sec_germ_eq f
  rw [stalk_d_germ] at hf
  obtain ⟨U, hxU, h₁, h₂, hU⟩ := exists_res_eq hf
  exact ⟨U, h₂, hxU, res K h₁ f, by rw [← res_diff, hU]⟩

/-- Closed sections in lowest degree of the source are determined by their images. -/
theorem eq_zero_of_sectionsHom_eq_zero {i j k : ℤ} (hi : i + 1 = j) (hk : j + 1 = k)
    (hK : IsZero (K.X i)) {V : Opens X} {f : sec K j V} (hf : diff K j k V f = 0)
    (h : sectionsHom φ j V f = 0) : f = 0 := by
  have (x : V) := exists_diff_eq_res (φ := φ) hi hk hf (t := 0) (by rw [h, map_zero]) x.2
  choose W hW hxW g hg using this
  refine eq_of_cover hW (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) fun x => ?_
  rw [← hg, eq_zero_of_isZero hK (g x), map_zero, map_zero]

/-- Closed sections in lowest degree of the target come from the source. -/
theorem exists_sectionsHom_eq {i j k : ℤ} (hi : i + 1 = j) (hk : j + 1 = k)
    (hK : IsZero (K.X i)) (hI : IsZero (I.X i)) {V : Opens X} {y : sec I j V}
    (hy : diff I j k V y = 0) : ∃ z : sec K j V, diff K j k V z = 0 ∧ sectionsHom φ j V z = y := by
  have (x : V) := exists_res_eq_add (φ := φ) hi hk hy x.2
  choose W hW hxW z t hz ht using this
  have ht' (x : V) : res I (hW x) y = sectionsHom φ j (W x) (z x) := by
    rw [ht, eq_zero_of_isZero hI (t x), map_zero, add_zero]
  have hcov : V ≤ ⨆ x, W x := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩
  obtain ⟨g, hg⟩ := exists_glue hW hcov z fun x y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_sectionsHom_eq_zero (φ := φ) hi hk hK ?_ ?_
    · rw [map_sub, ← res_diff, ← res_diff, hz, hz, map_zero, map_zero, sub_zero]
    · rw [map_sub, ← res_sectionsHom, ← res_sectionsHom, ← ht', ← ht', res_res, res_res, sub_self]
  exact ⟨g, eq_of_cover hW hcov fun x => by rw [res_diff, hg, hz, map_zero],
    eq_of_cover hW hcov fun x => by rw [res_sectionsHom, hg, ht']⟩

/-- A section of the target in lowest degree whose differential comes from the source, comes from
the source. -/
theorem exists_diff_eq_sectionsHom_eq {h i j k : ℤ} (hh : h + 1 = i) (hi : i + 1 = j)
    (hk : j + 1 = k) (hK : IsZero (K.X h)) (hI : IsZero (I.X h)) {V : Opens X} {w : sec K j V}
    (hw : diff K j k V w = 0) {t : sec I i V} (ht : diff I i j V t = sectionsHom φ j V w) :
    ∃ f : sec K i V, diff K i j V f = w ∧ sectionsHom φ i V f = t := by
  have (x : V) : ∃ (W : Opens X) (hW : W ≤ V), x.1 ∈ W ∧ ∃ f : sec K i W,
      diff K i j W f = res K hW w ∧ sectionsHom φ i W f = res I hW t := by
    obtain ⟨W, hW, hxW, f, hf⟩ := exists_diff_eq_res (φ := φ) hi hk hw ht x.2
    obtain ⟨z, hz, hs⟩ := exists_sectionsHom_eq (φ := φ) hh hi hK hI
      (y := res I hW t - sectionsHom φ i W f) (by
        rw [map_sub, ← res_diff, ht, diff_sectionsHom, hf, res_sectionsHom, sub_self])
    exact ⟨W, hW, hxW, f + z, by rw [map_add, hz, add_zero, hf],
      by rw [map_add, hs, add_sub_cancel]⟩
  choose W hW hxW f hf hf' using this
  have hcov : V ≤ ⨆ x, W x := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩
  obtain ⟨g, hg⟩ := exists_glue hW hcov f fun x y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_sectionsHom_eq_zero (φ := φ) hh hi hK ?_ ?_
    · rw [map_sub, ← res_diff, ← res_diff, hf, hf, res_res, res_res, sub_self]
    · rw [map_sub, ← res_sectionsHom, ← res_sectionsHom, hf', hf', res_res, res_res, sub_self]
  exact ⟨g, eq_of_cover hW hcov fun x => by rw [res_diff, hg, hf],
    eq_of_cover hW hcov fun x => by rw [res_sectionsHom, hg, hf']⟩

end ComplementaryLemmas.Hypercohomology
