/-
Resolutions by singular cochains.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.FlasqueSections
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Resolution

/-!
# Resolutions by singular cochains

On a Hausdorff space whose open sets are paracompact the canonical resolution of the presheaf of the
singular cochains of a degree is exact on sections, and the cochains without germs are an exact
complex.  On a contractible open set the singular cochains resolve the constants.

## Main results

* `ComparisonTheorems.DeligneWeights.exists_powerD_cochainPresheaf_eq`
* `ComparisonTheorems.DeligneWeights.exists_singularCoboundary_eq`
* `ComparisonTheorems.DeligneWeights.stalkExact_of_basis`
-/

open AlgebraicTopology CategoryTheory FarTopology.CochainSheaf Opposite FurtherNotions.Godement
  TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {S : TopCat.{0}} {q n : ℕ} {V W : Opens S}

/-- The first differential sends a section to the family of its germs. -/
theorem value_powerD_zero {F : Coefficients S} (t : F.obj (op V)) (x : S) (hx : x ∈ V) :
    value (powerD F 0 V t) x hx = F.germ V x hx t := by
  have h : powerD F 0 V t = ((toGerms S).app F).app (op V) t :=
    congrArg (fun g => (g.app (op V)).hom t) (differential_zero F)
  rw [h]
  rfl

/-- A closed family of germs of cochains is the family of germs of a cochain. -/
theorem exists_powerD_zero_eq [T2Space V] [ParacompactSpace V]
    (s : ((power 1).obj (cochainPresheaf ℚ S q)).obj (op V))
    (hs : powerD (cochainPresheaf ℚ S q) 1 V s = 0) :
    ∃ t, powerD (cochainPresheaf ℚ S q) 0 V t = s := by
  let F := cochainPresheaf ℚ S q
  choose W hW t hxW ht using fun x : V => exists_powerD_eq_powerRes (F := F) s hs x.2
  have hv (x : V) (y : S) (hy : y ∈ W x) : F.germ (W x) y hy (t x) = value s y (hW x hy) := by
    rw [← value_powerRes (hW x) s y hy, ← ht x, value_powerD_zero]
  have key {U U' : Opens S} (a : F.obj (op U)) (b : F.obj (op U')) (y : S) (hy : y ∈ U)
      (hy' : y ∈ U') (h : F.germ U y hy a = F.germ U' y hy' b) :
      ∃ (N : Opens S) (h : N ≤ U) (h' : N ≤ U'), y ∈ N ∧
        cochainRes ℚ (n := q) h a = cochainRes ℚ (n := q) h' b := by
    obtain ⟨N, hyN, i, i', hi⟩ := TopCat.Presheaf.germ_eq F y hy hy' a b h
    exact ⟨N, leOfHom i, leOfHom i', hyN, hi⟩
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' (cochainSheaf ℚ S q) W V
    (fun x => homOfLE (hW x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩)
    (fun x => toSection ℚ (W x) (t x)) (fun x y => by
      refine eq_of_locally_eq (k := ℚ) (n := q) fun z hz => ?_
      obtain ⟨N, h, h', hzN, hN⟩ :=
        key (t x) (t y) z hz.1 hz.2 ((hv x z hz.1).trans (hv y z hz.2).symm)
      refine ⟨N, le_inf h h', hzN, ?_⟩
      refine (sectionRes_sectionRes (le_inf h h') inf_le_left _).trans
        ((toSection_cochainRes h (t x)).symm.trans ((congrArg _ hN).trans
          ((toSection_cochainRes h' (t y)).trans
            (sectionRes_sectionRes (le_inf h h') inf_le_right _).symm))))
  obtain ⟨φ, rfl⟩ := toSection_surjective (k := ℚ) u
  refine ⟨φ, value_ext fun x hx => ?_⟩
  rw [value_powerD_zero]
  obtain ⟨N, hN, hxN, h⟩ := exists_cochainRes_eq (k := ℚ) (φ := cochainRes ℚ (hW ⟨x, hx⟩) φ)
    (ψ := t ⟨x, hx⟩) ((toSection_cochainRes _ φ).trans (hu ⟨x, hx⟩)) (hxW ⟨x, hx⟩)
  refine Eq.trans ?_ (hv ⟨x, hx⟩ x (hxW ⟨x, hx⟩))
  have h1 := TopCat.Presheaf.germ_res_apply F (homOfLE (hN.trans (hW ⟨x, hx⟩))) x hxN φ
  have h2 := TopCat.Presheaf.germ_res_apply F (homOfLE hN) x hxN (t ⟨x, hx⟩)
  exact h1.symm.trans ((congrArg (F.germ N x hxN) h).trans h2)

/-- **The Godement resolution of the singular cochains is exact on sections.** -/
theorem exists_powerD_cochainPresheaf_eq [T2Space S] (hS : ∀ V : Opens S, ParacompactSpace V)
    (s : ((power (n + 1)).obj (cochainPresheaf ℚ S q)).obj (op V))
    (hs : powerD (cochainPresheaf ℚ S q) (n + 1) V s = 0) :
    ∃ t, powerD (cochainPresheaf ℚ S q) n V t = s :=
  exists_powerD_eq (F := cochainPresheaf ℚ S q) (fun h => cochainRes_surjective (k := ℚ) (n := q) h)
    (fun V s hs => have := hS V; exists_powerD_zero_eq s hs) n V s hs

/-- A cochain without germs gives the zero section. -/
theorem powerD_zero_eq_zero_iff (φ : singularCochain V ℚ q) :
    powerD (cochainPresheaf ℚ S q) 0 V φ = 0 ↔ toSection ℚ V φ = 0 := by
  let F := cochainPresheaf ℚ S q
  constructor
  · intro h
    refine eq_of_locally_eq (k := ℚ) (n := q) fun x hx => ?_
    have h0 : F.germ V x hx φ = F.germ V x hx (0 : singularCochain V ℚ q) := by
      rw [← value_powerD_zero (F := F), h]
      exact (map_zero (F.germ V x hx).hom).symm
    obtain ⟨N, hxN, i, i', hi⟩ := TopCat.Presheaf.germ_eq F x hx hx _ _ h0
    refine ⟨N, leOfHom i, hxN, (toSection_cochainRes _ _).symm.trans
      ((congrArg _ hi).trans ((toSection_cochainRes (leOfHom i') 0).trans ?_))⟩
    rw [map_zero]
  · intro h
    refine value_ext fun x hx => ?_
    obtain ⟨N, hN, hxN, he⟩ := exists_cochainRes_eq (k := ℚ) (φ := φ) (ψ := 0)
      (h.trans (map_zero _).symm) hx
    rw [value_powerD_zero]
    have h1 := TopCat.Presheaf.germ_res_apply F (homOfLE hN) x hxN φ
    refine h1.symm.trans ((congrArg (F.germ N x hxN) (he.trans (map_zero _))).trans (map_zero _))

/-- **A closed cochain without germs is the coboundary of one.** -/
theorem exists_singularCoboundary_eq {φ : singularCochain V ℚ (q + 1)}
    (hφ : singularCoboundary ℚ V ℚ (q + 1) φ = 0)
    (h : powerD (cochainPresheaf ℚ S (q + 1)) 0 V φ = 0) :
    ∃ ψ : singularCochain V ℚ q, powerD (cochainPresheaf ℚ S q) 0 V ψ = 0 ∧
      singularCoboundary ℚ V ℚ q ψ = φ := by
  obtain ⟨𝒰, ho, hc, hv⟩ := (toSection_eq_zero_iff φ).1 ((powerD_zero_eq_zero_iff φ).1 h)
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ := by
    rw [← hc, Set.sUnion_eq_biUnion]
    exact Set.iUnion₂_congr fun V hV => (ho V hV).interior_eq
  obtain ⟨ψ, hψ, hdψ⟩ := (exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰).2.2 q φ hv hφ
  exact ⟨ψ, (powerD_zero_eq_zero_iff ψ).2 ((toSection_eq_zero_iff ψ).2 ⟨𝒰, ho, hc, hψ⟩), hdψ⟩

/-- A closed cochain of degree zero without germs is zero. -/
theorem eq_zero_of_powerD_eq_zero {φ : singularCochain V ℚ 0}
    (hφ : singularCoboundary ℚ V ℚ 0 φ = 0) (h : powerD (cochainPresheaf ℚ S 0) 0 V φ = 0) :
    φ = 0 := by
  obtain ⟨𝒰, ho, hc, hv⟩ := (toSection_eq_zero_iff φ).1 ((powerD_zero_eq_zero_iff φ).1 h)
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ := by
    rw [← hc, Set.sUnion_eq_biUnion]
    exact Set.iUnion₂_congr fun V hV => (ho V hV).interior_eq
  exact (exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰).2.1 φ hv hφ

/-! ### The constants -/

/-- Maps that are exact on the sections over a basis of open sets are exact on stalks. -/
theorem stalkExact_of_basis {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    (h : ∀ x ∈ V, ∀ U : Opens S, x ∈ U → ∃ W ≤ U, x ∈ W ∧
      ∀ s : B.obj (op W), g.app (op W) s = 0 → ∃ t, f.app (op W) t = s) : StalkExact f g V := by
  intro x hx s
  constructor
  · intro hs
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq B s
    have h0 : C.germ U x hU (g.app (op U) s) = C.germ U x hU 0 :=
      ((TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU g s).symm.trans hs).trans
        (map_zero _).symm
    obtain ⟨U', hx', i, i', hi⟩ := TopCat.Presheaf.germ_eq C x hU hU _ _ h0
    obtain ⟨W, hW, hxW, hWs⟩ := h x hx U' hx'
    have h1 : g.app (op W) (B.map (homOfLE (hW.trans (leOfHom i))).op s) = 0 := by
      refine (congrArg (fun k => k.hom s)
        (g.naturality (homOfLE (hW.trans (leOfHom i))).op)).trans ?_
      have h2 := congrArg (C.map (homOfLE hW).op) hi
      have h3 (j : U' ⟶ U) (t : C.obj (op U)) : C.map (homOfLE hW).op (C.map j.op t) =
          C.map (homOfLE (hW.trans (leOfHom j))).op t :=
        (congrArg (fun k => k.hom t) (C.map_comp j.op (homOfLE hW).op)).symm
      rw [h3, h3] at h2
      exact h2.trans (map_zero _)
    obtain ⟨t, ht⟩ := hWs _ h1
    refine ⟨A.germ W x hxW t, ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f t).trans ?_
    exact (congrArg (B.germ W x hxW) ht).trans (TopCat.Presheaf.germ_res_apply B _ x hxW s)
  · rintro ⟨a, rfl⟩
    have h0 : (TopCat.Presheaf.stalkFunctor _ x).map f ≫ (TopCat.Presheaf.stalkFunctor _ x).map g =
        0 := by
      rw [← Functor.map_comp, hfg, Functor.map_zero]
    exact congrArg (fun k => k.hom a) h0

/-- On a contractible open set a closed cochain of positive degree is a coboundary. -/
theorem exists_singularCoboundary_eq_of_contractible [ContractibleSpace W]
    {φ : singularCochain W ℚ (q + 1)} (hφ : singularCoboundary ℚ W ℚ (q + 1) φ = 0) :
    ∃ ψ, singularCoboundary ℚ W ℚ q ψ = φ := by
  have h0 : Subsingleton (singularCohomologyB ℚ W ℚ (q + 1)) :=
    subsingleton_singularCohomology_of_contractibleSpace ℚ W ℚ (n := q + 1) (by omega)
  have h : φ ∈ singularCoboundariesB ℚ W ℚ (q + 1) := singularCohomologyB.mk_eq_zero_iff.1
    (@Subsingleton.elim (singularCohomologyB ℚ W ℚ (q + 1)) h0
      (Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩) 0)
  exact mem_singularCoboundaries_succ_iff.1 h

/-- On a contractible open set a closed cochain of degree zero is constant. -/
theorem exists_eq_const_of_contractible [ContractibleSpace W]
    {φ : singularCochain W ℚ 0} (hφ : singularCoboundary ℚ W ℚ 0 φ = 0) :
    ∃ c : ℚ, φ = fun _ => c := by
  obtain ⟨x⟩ : Nonempty W := inferInstance
  have he : (Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩ :
      singularCohomologyB ℚ W ℚ 0) =
      Submodule.Quotient.mk (constantCocycle ℚ W (φ (SingularSimplex.vertexAt x))) := by
    apply (singularCohomologyZeroEquivOfPathConnected ℚ W ℚ).injective
    exact (singularCohomologyZeroEquivOfPathConnected_mk _ x).trans
      (singularCohomologyZeroEquivOfPathConnected_mk
        (constantCocycle ℚ W (φ (SingularSimplex.vertexAt x))) x).symm
  exact ⟨_, sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1
    (singularCohomologyB.mk_eq_mk_iff.1 he))⟩

end ComparisonTheorems.DeligneWeights
