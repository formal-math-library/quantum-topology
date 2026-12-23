import Canon.Lemmas.DerivedGeometry.DGModule.UnaryQuasiIso

/-!
# Quasi-isomorphisms of tuples satisfy two out of three

A map of tuples over one algebra along a bijection of the positions is given by one map of modules
for each position, and it is a quasi-isomorphism exactly when these are.

## Main results

* `DerivedGeometry.ModuleTuple.exists_maps_eq`, `DerivedGeometry.ModuleTuple.isQuasiIso_iff`;
* `DerivedGeometry.ModuleTuple.IsQuasiIso.of_precomp`,
  `DerivedGeometry.ModuleTuple.IsQuasiIso.of_postcomp`: two out of three.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {m n o : FinPtd.{u}}
  {M : Fin m.card → DGModule R.obj} {N : Fin n.card → DGModule R.obj}
  {P : Fin o.card → DGModule R.obj} {f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩}
  {g : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, o, P⟩}

/-- A map along a bijection of the positions is given by one map of modules for each position. -/
theorem exists_maps_eq (hA : f.algHom = 𝟙 R) (hf : IsIso f.indexHom) :
    ∃ (src : Fin n.card → Fin m.card) (q : ∀ j, M (src j) ⟶ N j),
      (∀ j, fibre f.indexHom j = {src j}) ∧
        ∀ j x, (f.maps j).toFun x = (q j).toLinearMap (x (src j)).val := by
  obtain ⟨φ, α, maps⟩ := f
  obtain rfl : φ = 𝟙 R := hA
  choose src hsrc using fun j : Fin n.card => exists_fibre_eq_singleton α j
  choose q hq using fun j => MultilinearMap.exists_hom_eq (A := R.obj) (maps j) (hsrc j)
  exact ⟨src, q, hsrc, hq⟩

/-- Such a map is a quasi-isomorphism exactly when the maps of modules are. -/
theorem isQuasiIso_iff [IsIso f.indexHom] {src : Fin n.card → Fin m.card}
    (hsrc : ∀ j, fibre f.indexHom j = {src j}) {q : ∀ j, M (src j) ⟶ N j}
    (hq : ∀ j x, (f.maps j).toFun x = (q j).toLinearMap (x (src j)).val) :
    IsQuasiIso f ↔ ∀ j, DGModule.quasiIsomorphisms R.obj (q j) := by
  refine ⟨fun h j l => ?_, fun h => isQuasiIso_of_maps_eq f src hsrc q h hq⟩
  have hs (x : (M (src j)).carrier) (hx : x ∈ (M (src j)).deg l) :
      (f.maps j).single (src j) l x hx = (q j).toLinearMap x := (hq j _).trans (by simp)
  obtain ⟨h₁, h₂⟩ := h.2 (src j) j (mem_fibre.1 (hsrc j ▸ Finset.mem_singleton_self _)) l
  refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ((hs x hx.1).symm ▸ hb)⟩
  obtain ⟨x, hx, hxy⟩ := h₁ y hy
  exact ⟨x, hx, hs x hx.1 ▸ hxy⟩

/-- The composite is given by the composites. -/
theorem comp_maps_eq_of_maps_eq {sf : Fin n.card → Fin m.card} {qf : ∀ j, M (sf j) ⟶ N j}
    (hsf : ∀ j, fibre f.indexHom j = {sf j})
    (hqf : ∀ j x, (f.maps j).toFun x = (qf j).toLinearMap (x (sf j)).val)
    {sg : Fin o.card → Fin n.card} {qg : ∀ j, N (sg j) ⟶ P j}
    (hsg : ∀ j, fibre g.indexHom j = {sg j})
    (hqg : ∀ j x, (g.maps j).toFun x = (qg j).toLinearMap (x (sg j)).val) :
    (∀ j, fibre (f ≫ g).indexHom j = {sf (sg j)}) ∧
      ∀ j x, ((f ≫ g).maps j).toFun x =
        (qf (sg j) ≫ qg j).toLinearMap (x (sf (sg j))).val := by
  have hfib (j : Fin o.card) : fibre (f ≫ g).indexHom j = {sf (sg j)} := by
    ext a
    rw [mem_fibre, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1
        (show (f.indexHom a).bind g.indexHom = some j from h)
      obtain rfl : b = sg j := Finset.mem_singleton.1 (hsg j ▸ mem_fibre.2 hb')
      exact Finset.mem_singleton.1 (hsf (sg j) ▸ mem_fibre.2 hb)
    · rintro rfl
      have hb : f.indexHom (sf (sg j)) = some (sg j) :=
        mem_fibre.1 ((hsf _).symm ▸ Finset.mem_singleton_self _)
      exact (congrArg (fun o => o.bind g.indexHom) hb).trans
        (mem_fibre.1 ((hsg _).symm ▸ Finset.mem_singleton_self _))
  refine ⟨hfib, fun j x => ?_⟩
  change ((crossing f.indexHom (fibre (f ≫ g).indexHom j) _).negOnePow : ℤ) • _ = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · exact (hqg j _).trans (congrArg (qg j).toLinearMap (hqf (sg j) x))
  · intro a ha b hb h
    rw [hfib, Finset.mem_singleton] at ha hb
    exact lt_irrefl _ (ha.trans hb.symm ▸ h.1)

/-- If the first of two maps and their composite are quasi-isomorphisms, so is the second. -/
theorem IsQuasiIso.of_precomp (hf : IsQuasiIso f) (hfg : IsQuasiIso (f ≫ g))
    (hfA : f.algHom = 𝟙 R) (hgA : g.algHom = 𝟙 R) : IsQuasiIso g := by
  have := hf.1
  have h : IsIso (f.indexHom ≫ g.indexHom) := hfg.1
  have : IsIso (f ≫ g).indexHom := h
  have hg : IsIso g.indexHom := IsIso.of_isIso_comp_left f.indexHom g.indexHom
  obtain ⟨sf, qf, hsf, hqf⟩ := exists_maps_eq hfA hf.1
  obtain ⟨sg, qg, hsg, hqg⟩ := exists_maps_eq hgA hg
  obtain ⟨hs, hq⟩ := comp_maps_eq_of_maps_eq hsf hqf hsg hqg
  exact (isQuasiIso_iff hsg hqg).2 fun j =>
    (DGModule.quasiIsomorphisms R.obj).of_precomp (qf (sg j)) (qg j)
      ((isQuasiIso_iff hsf hqf).1 hf _) ((isQuasiIso_iff hs hq).1 hfg j)

/-- If the second of two maps and their composite are quasi-isomorphisms, so is the first. -/
theorem IsQuasiIso.of_postcomp (hg : IsQuasiIso g) (hfg : IsQuasiIso (f ≫ g))
    (hfA : f.algHom = 𝟙 R) (hgA : g.algHom = 𝟙 R) : IsQuasiIso f := by
  have := hg.1
  have h : IsIso (f.indexHom ≫ g.indexHom) := hfg.1
  have : IsIso (f ≫ g).indexHom := h
  have hf : IsIso f.indexHom := IsIso.of_isIso_comp_right f.indexHom g.indexHom
  obtain ⟨sf, qf, hsf, hqf⟩ := exists_maps_eq hfA hf
  obtain ⟨sg, qg, hsg, hqg⟩ := exists_maps_eq hgA hg.1
  obtain ⟨hs, hq⟩ := comp_maps_eq_of_maps_eq hsf hqf hsg hqg
  refine (isQuasiIso_iff hsf hqf).2 fun i => ?_
  obtain ⟨j, rfl⟩ : ∃ j, sg j = i := by
    obtain ⟨j, hj⟩ : ∃ j, g.indexHom i = some j := by
      have h₁ : (g.indexHom i).bind (inv g.indexHom) = some i :=
        congrFun (IsIso.hom_inv_id g.indexHom) i
      obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h₁
      exact ⟨j, hj⟩
    exact ⟨j, (Finset.mem_singleton.1 (hsg j ▸ mem_fibre.2 hj)).symm⟩
  exact (DGModule.quasiIsomorphisms R.obj).of_postcomp (qf (sg j)) (qg j)
    ((isQuasiIso_iff hsg hqg).1 hg j) ((isQuasiIso_iff hs hq).1 hfg j)

end DerivedGeometry.ModuleTuple
