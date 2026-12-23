import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.TwistedRestriction
import Canon.Lemmas.PDG.StringSummands

/-!
# The shifts of a p-DG algebra are compact generators

Over a field every morphism of the derived category out of a shifted copy `A{r}` of the algebra is
the class of a morphism of modules, that is of a cycle of degree `r`. So `A{r}` is compact, and an
object that receives no morphism but zero from any of them is zero.

## Main results

* `Checks.CompactFree.exists_map_eq`: morphisms out of `A{r}` come from morphisms of modules.
* `Checks.CompactFree.isCompact_regular`: the module `A{r}` is compact.
* `Checks.CompactFree.isZero_of_forall_eq_zero`: the modules `A{r}` generate the derived category.
-/

noncomputable section

open CategoryTheory Limits PDG

namespace Checks.CompactFree

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- The morphism out of `A{r}` that sends `1` to a cycle of degree `r`. -/
def ofCycle {M : Mod A} {r : ℤ} (y : M.carrier) (hy : y ∈ M.grading r) (hd : M.d y = 0) :
    (Mod.regular A).shift r ⟶ M where
  toLinearMap := LinearMap.toSpanSingleton A.carrier M.carrier y
  map_mem i a ha := by
    have := M.smul_mem (show a ∈ A.grading (i - r) from ha) hy
    rwa [sub_add_cancel] at this
  map_d := show ∀ a : A.carrier, A.d a • y = M.d (a • y) from fun a => by
    rw [M.leibniz, hd, smul_zero, add_zero]

omit [CharP k p] in
/-- On a cycle only the last term of a homotopy sum remains. -/
theorem homotopySum_of_cycle {M N : Mod A} {h : M.carrier → N.carrier} (h0 : h 0 = 0)
    {m : M.carrier} (hd : M.d m = 0) : Mod.homotopySum h m = (N.d ^ (p - 1)) (h m) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (Finset.sum_eq_single (p - 1) (fun i hi hne => ?_) fun hi => ?_).trans ?_
  · have := Finset.mem_range.1 hi
    rw [show p - 1 - i = (p - 1 - i - 1) + 1 by omega, pow_succ, Module.End.mul_apply, hd, map_zero,
      h0, map_zero]
  · exact absurd (Finset.mem_range.2 (by omega)) hi
  · rw [Nat.sub_self, pow_zero, Module.End.one_apply]

omit [CharP k p] in
/-- A quasi-isomorphism hits every cycle up to the last power of the differential. -/
theorem exists_cycle {M N : Mod A} {s : M ⟶ N} (hs : IsQuasiIso s) {r : ℤ} {y : N.carrier}
    (hy : y ∈ N.grading r) (hd : N.d y = 0) :
    ∃ x ∈ M.grading r, M.d x = 0 ∧ ∃ w ∈ N.grading (r - ((p : ℤ) - 1) * δ),
      s.toLinearMap x - y = (N.d ^ (p - 1)) w := by
  obtain ⟨g, hg, hgd, -, h, hh, hN⟩ := hs
  exact ⟨g y, hg r y hy, by rw [← hgd, hd, map_zero], h y, hh r y hy,
    (hN y).trans (homotopySum_of_cycle (map_zero h) hd)⟩

/-- Cycles that differ by the last power of the differential give homotopic morphisms. -/
theorem map_ofCycle_eq {N : Mod A} {r : ℤ} {y z w : N.carrier} (hy : y ∈ N.grading r)
    (hyd : N.d y = 0) (hz : z ∈ N.grading r) (hzd : N.d z = 0)
    (hw : w ∈ N.grading (r - ((p : ℤ) - 1) * δ)) (h : z - y = (N.d ^ (p - 1)) w) :
    (toHomotopy A).map (ofCycle z hz hzd) = (toHomotopy A).map (ofCycle y hy hyd) := by
  let H : ((Mod.regular A).shift r).carrier →ₗ[A.carrier] N.carrier :=
    LinearMap.toSpanSingleton A.carrier N.carrier w
  refine (functor_map_eq_iff _ _).2 ⟨H, fun i a ha => ?_, fun a => ?_⟩
  · have := N.smul_mem (show a ∈ A.grading (i - r) from ha) hw
    rwa [show i - r + (r - ((p : ℤ) - 1) * δ) = i - ((p : ℤ) - 1) * δ by ring] at this
  · have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    have key := Mod.homotopySum_smul (M := (Mod.regular A).shift r) H a (1 : A.carrier)
    rw [homotopySum_of_cycle (M := (Mod.regular A).shift r) (map_zero H) h1,
      show H (1 : A.carrier) = w from one_smul _ w, ← h] at key
    exact (smul_sub (show A.carrier from a) z y).symm.trans
      (key.symm.trans (congrArg (Mod.homotopySum H) (mul_one (show A.carrier from a))))

omit [Fact p.Prime] [CharP k p] in
/-- Every morphism out of `A{r}` is that of a cycle. -/
theorem exists_ofCycle_eq {M : Mod A} {r : ℤ} (f : (Mod.regular A).shift r ⟶ M) :
    ∃ (y : M.carrier) (hy : y ∈ M.grading r) (hd : M.d y = 0), ofCycle y hy hd = f := by
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  refine ⟨f.toLinearMap (1 : A.carrier), f.map_mem r (1 : A.carrier) ?_, ?_, ?_⟩
  · change (1 : A.carrier) ∈ A.grading (r - r)
    rw [sub_self]
    exact A.isPDGAlgebra.graded.one_mem
  · exact (f.map_d (1 : A.carrier)).symm.trans ((congrArg f.toLinearMap h1).trans (map_zero _))
  · refine Mod.hom_ext fun a => ?_
    exact (f.toLinearMap.map_smul a (1 : A.carrier)).symm.trans
      (congrArg f.toLinearMap (mul_one (show A.carrier from a)))

/-- Every morphism of the derived category out of `A{r}` comes from a morphism of modules. -/
theorem exists_map_eq {M : Mod A} {r : ℤ}
    (f : toDerived ((Mod.regular A).shift r) ⟶ toDerived M) :
    ∃ g : (Mod.regular A).shift r ⟶ M, (derivedQ A).map ((toHomotopy A).map g) = f := by
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (derivedQ A) (quasiIso A) f
  obtain ⟨s, hs, hsφ⟩ := φ.hs
  obtain ⟨a, ha⟩ := (toHomotopy A).map_surjective φ.f
  obtain ⟨y, hy, hyd, rfl⟩ := exists_ofCycle_eq a
  obtain ⟨x, hx, hxd, w, hw, h⟩ := exists_cycle hs hy hyd
  refine ⟨ofCycle x hx hxd, ?_⟩
  have := Localization.inverts (derivedQ A) (quasiIso A) φ.s φ.hs
  have hc : (toHomotopy A).map (ofCycle x hx hxd) ≫ φ.s = φ.f := by
    rw [← hsφ, ← ha, ← map_ofCycle_eq hy hyd (s.map_mem r x hx)
      (by rw [← s.map_d, hxd, map_zero]) hw h]
    refine ((toHomotopy A).map_comp _ s).symm.trans (congrArg (toHomotopy A).map ?_)
    exact Mod.hom_ext fun a => s.toLinearMap.map_smul a x
  rw [hφ]
  exact (cancel_mono ((derivedQ A).map φ.s)).1 (((derivedQ A).map_comp _ _).symm.trans
    ((congrArg (derivedQ A).map hc).trans (φ.map_comp_map_s (derivedQ A) _).symm))

/-- The module `A{r}` is compact. -/
theorem isCompact_regular (r : ℤ) : IsCompact.{u} (toDerived ((Mod.regular A).shift r)) := by
  have hfin : Module.Finite A.carrier ((Mod.regular A).shift r).carrier :=
    inferInstanceAs (Module.Finite A.carrier A.carrier)
  have hX := (isCompact_iff_exists_sigma _).1 (isCompact_toHomotopy ((Mod.regular A).shift r))
  intro ι Z c hc f
  obtain ⟨Y, rfl⟩ : ∃ Y : ι → HomotopyCategory A, (fun i => (derivedQ A).obj (Y i)) = Z :=
    ⟨fun i => (Localization.Construction.objEquiv _).symm (Z i), rfl⟩
  have hst (J : Type u) := isStableUnderCoproductsOfShape_quasiIso (A := A) J
  obtain ⟨hQ⟩ := Localization.nonempty_isColimit_cofan (derivedQ A) (quasiIso A) Y
  let e : c.pt ≅ (derivedQ A).obj (∐ Y) := hc.coconePointUniqueUpToIso hQ
  have he : ∀ i, c.inj i ≫ e.hom = (derivedQ A).map (Sigma.ι Y i) := fun i =>
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hQ (Discrete.mk i)
  obtain ⟨g, hg⟩ := exists_map_eq (M := (∐ Y).as) (f ≫ e.hom)
  obtain ⟨s, g', hg'⟩ := hX ι Y ((toHomotopy A).map g)
  obtain ⟨hs⟩ := Localization.nonempty_isColimit_cofan (derivedQ A) (quasiIso A) fun i : s => Y i
  refine ⟨s, _, hs, (derivedQ A).map g', ?_⟩
  have hinc : Cofan.IsColimit.desc hs (fun i => c.inj i) ≫ e.hom =
      (derivedQ A).map (Limits.Sigma.desc fun i : s => Sigma.ι Y i) := by
    refine Cofan.IsColimit.hom_ext hs _ _ fun i => ?_
    rw [← Category.assoc, Cofan.IsColimit.fac, he]
    exact (congrArg (derivedQ A).map (Sigma.ι_desc (fun i : s => Sigma.ι Y i) i)).symm.trans
      ((derivedQ A).map_comp _ _)
  exact (cancel_mono e.hom).1 ((Category.assoc _ _ _).trans
    ((congrArg ((derivedQ A).map g' ≫ ·) hinc).trans (((derivedQ A).map_comp _ _).symm.trans
      ((congrArg (derivedQ A).map hg').trans hg))))

/-- If a cycle gives the morphism zero of the derived category, it is a value of the last power of
the differential. -/
theorem mem_range_of_map_eq_zero {M : Mod A} {r : ℤ} {y : M.carrier} (hy : y ∈ M.grading r)
    (hd : M.d y = 0) (h : (derivedQ A).map ((toHomotopy A).map (ofCycle y hy hd)) = 0) :
    y ∈ LinearMap.range (M.d ^ (p - 1)) := by
  have h0 : (derivedQ A).map ((toHomotopy A).map (0 : (Mod.regular A).shift r ⟶ M)) = 0 := by
    rw [Functor.map_zero, Functor.map_zero]
  obtain ⟨Z, s, ⟨t, ht, rfl⟩, hs⟩ :=
    (MorphismProperty.map_eq_iff_postcomp (derivedQ A) (quasiIso A) _ _).1 (h.trans h0.symm)
  obtain ⟨H, -, hH⟩ := (functor_map_eq_iff _ _).1 ((((toHomotopy A).map_comp _ t).trans hs).trans
    ((toHomotopy A).map_comp 0 t).symm)
  obtain ⟨g, -, hgd, ⟨h', -, hh'⟩, -⟩ := show IsQuasiIso (M := M) (N := Z.as) t from ht
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  have ht : t.toLinearMap y = (Z.as.d ^ (p - 1)) (H (1 : A.carrier)) :=
    (show t.toLinearMap y = t.toLinearMap ((1 : A.carrier) • y) - t.toLinearMap (0 : M.carrier) by
      rw [one_smul, map_zero, sub_zero]).trans ((hH (1 : A.carrier)).trans
        (homotopySum_of_cycle (M := (Mod.regular A).shift r) (map_zero H) h1))
  have hg : g (t.toLinearMap y) - y = (M.d ^ (p - 1)) (h' y) :=
    (hh' y).trans (homotopySum_of_cycle (map_zero h') hd)
  rw [ht, Mod.map_d_pow hgd] at hg
  exact ⟨g (H (1 : A.carrier)) - h' y, by rw [map_sub, ← hg, sub_sub_cancel]⟩

omit [CharP k p] in
/-- A `p`-complex all of whose cycles are values of the last power of the differential is
contractible. -/
theorem isNullHomotopic_id {M : Mod A}
    (h : ∀ r, ∀ y ∈ M.grading r, M.d y = 0 → y ∈ LinearMap.range (M.d ^ (p - 1))) :
    IsNullHomotopic k (M := M) (N := M) fun m => m := by
  classical
  let dM := M.isInternal.chooseDecomposition
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ι, a, e, v, b, hv, hb⟩ :=
    PComplex.exists_string_basis M.grading M.map_mem M.pow_eq_zero
  have hbd : ∀ x, b x ∈ M.grading (e x.1 + (x.2 : ℕ) * δ) := fun x =>
    hb x ▸ PComplex.pow_mem M.map_mem _ (hv x.1).1
  have ha : ∀ t, a t = p - 1 := fun t => by
    have hlast : M.d (b ⟨t, Fin.last (a t)⟩) = 0 := by
      rw [hb, ← Module.End.mul_apply, ← pow_succ']
      exact (hv t).2.2
    have hmem := PComplex.range_pow_pred_le_span b (fun t => (hv t).2.1) (fun t => (hv t).2.2) hb
      (h _ _ (hbd _) hlast)
    by_contra hne
    exact b.linearIndependent.notMem_span_image (s := {x | a x.1 = p - 1}) hne hmem
  obtain ⟨H, hH, hsum⟩ := PComplex.exists_homotopy_stringProj b (fun t => (hv t).2.2) hb hp
    (s := Set.univ) fun t _ => ha t
  refine ⟨H, fun n m hm => ?_, fun m => ?_⟩
  · rw [PComplex.piece_eq_span b _ hbd n] at hm
    refine (Submodule.span_le (p := (M.grading (n - ((p : ℤ) - 1) * δ)).comap H)).mpr ?_ hm
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases hH x with h0 | ⟨h0, hx⟩
    · rw [h0]
      exact zero_mem _
    · rw [h0, hx, Nat.cast_sub hp, Nat.cast_one, add_sub_cancel_right]
      exact (hv x.1).1
  · have hid : PComplex.stringProj b Set.univ = LinearMap.id :=
      b.ext fun x => by rw [PComplex.stringProj_basis, if_pos (Set.mem_univ _), LinearMap.id_apply]
    have := (LinearMap.congr_fun (hid.symm.trans hsum) m).trans (LinearMap.sum_apply _ _ m)
    rw [← Finset.sum_range_reflect] at this
    refine this.trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.mp hi; omega]
    rfl

/-- An object without morphisms but zero from the modules `A{r}` is zero. -/
theorem isZero_of_forall_eq_zero (X : DerivedCategory A)
    (h : ∀ (r : ℤ) (f : toDerived ((Mod.regular A).shift r) ⟶ X), f = 0) : IsZero X := by
  obtain ⟨M, rfl⟩ : ∃ M, toDerived M = X :=
    ⟨((Localization.Construction.objEquiv _).symm X).as, rfl⟩
  have hM := isNullHomotopic_id fun r y hy hd => mem_range_of_map_eq_zero hy hd (h r _)
  have hq : IsQuasiIso (0 : M ⟶ M) :=
    ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero M.d).symm, hM.neg.congr fun m => by simp,
      hM.neg.congr fun m => by simp⟩
  have : IsIso ((derivedQ A).map ((toHomotopy A).map (0 : M ⟶ M))) :=
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨0, hq, rfl⟩
  rw [Functor.map_zero, Functor.map_zero] at this
  exact (IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ this)

end Checks.CompactFree
