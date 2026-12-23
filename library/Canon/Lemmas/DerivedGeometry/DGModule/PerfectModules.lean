import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.SmallRetract
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# Perfect dg modules as a thick subcategory

A dg module over a dg algebra is perfect exactly when it lies in the smallest class of modules that
holds the shifts of the algebra and is closed under quasi-isomorphisms, cones and retracts.  A
semifree module is perfect exactly when it is compact: a map from it to a sum is homotopic to one
to finitely many summands.

See more: Lurie, *Higher algebra*, Definition 7.2.4.1 and Proposition 7.2.4.2.

## Main results

* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.isSmall`: perfect modules are compact.
* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.cone`: cones.
* `DerivedGeometry.DGModule.IsPerfect.of_retract`: retracts.
* `DerivedGeometry.DGModule.isPerfect_iff_of_quasiIso`: quasi-isomorphic modules.
* `DerivedGeometry.DGModule.isPerfect_iff_forall`: the smallest class.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

namespace SemifreeModule

variable {M N P Q F : SemifreeModule A}

/-- The coefficient of a generator. -/
def coeff (P : SemifreeModule A) (j : P.basis) : P.toDGModule.carrier →+ A.carrier :=
  Finsupp.applyAddHom j

/-- A coefficient that vanishes on the images of all generators vanishes on every image. -/
theorem coeff_eq_zero {n : ℤ} {f : F.toDGModule.carrier →+ P.toDGModule.carrier}
    (hf : f ∈ gradedHom F.toDGModule P.toDGModule n) {j : P.basis}
    (h : ∀ b, P.coeff j (f (F.gen b).val) = 0) (x : F.toDGModule.carrier) :
    P.coeff j (f x) = 0 := by
  rw [apply_congr hf (extendDeg_mem n fun b => hf.1 (F.gen_mem b)) x
    fun b _ => (extendDeg_gen n (fun b => f (F.gen b).val) b).symm]
  change F.basis →₀ A.carrier at x
  induction x using Finsupp.induction_linear with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | add x y hx hy =>
    exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (by rw [hx, hy, add_zero]))
  | single b a =>
    rw [extendDeg_single]
    exact (congrArg (_ * ·) (h b)).trans (mul_zero _)

/-- Into a module whose generators fall into parts, a map out of a retract of a finite module is
homotopic to a map into finitely many parts. -/
theorem IsRetractOfFinite.exists_support (hQ : Q.IsRetractOfFinite) {J : Type*} (c : P.basis → J)
    {n : ℤ} {f : Q.toDGModule.carrier →+ P.toDGModule.carrier}
    (hf : f ∈ homCycles Q.toDGModule P.toDGModule n) :
    ∃ (s : Finset J), ∃ g ∈ homCycles Q.toDGModule P.toDGModule n,
        f - g ∈ homBoundaries Q.toDGModule P.toDGModule n ∧
          ∀ x j, c j ∉ s → P.coeff j (g x) = 0 := by
  classical
  obtain ⟨F, hF, i, hi, r, hr, h⟩ := hQ
  have := Fintype.ofFinite F.basis
  have hfr : f.comp r ∈ homCycles F.toDGModule P.toDGModule n :=
    comp_mem_homCycles (zero_add n) hf hr
  refine ⟨Finset.univ.biUnion fun b => (show P.basis →₀ A.carrier from
    f (r (F.gen b).val)).support.image c, _, comp_mem_homCycles (zero_add n) hfr hi, ?_,
      fun x j hj => coeff_eq_zero hfr.1 (fun b => ?_) (i x)⟩
  · rw [AddMonoidHom.comp_assoc]
    nth_rw 1 [← f.comp_id]
    rw [← AddMonoidHom.comp_sub]
    exact comp_boundary_right (zero_add n) hf h
  · by_contra hb
    exact hj (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem c
      (Finsupp.mem_support_iff.2 hb)⟩)

/-- Retracts of finite modules are small. -/
theorem IsRetractOfFinite.isSmall (hQ : Q.IsRetractOfFinite) : IsSmall Q := fun P J c _ f => by
  obtain ⟨s, g, hg, h, hs⟩ := hQ.exists_support c (toHomCycle f).2
  obtain ⟨f', hf'⟩ := exists_toHomCycle hg.1 hg.2
  obtain rfl : (toHomCycle f').1 = g := AddMonoidHom.ext hf'
  exact ⟨s, f', h, hs⟩

/-- The cone of a map between retracts of finite modules is one. -/
theorem IsRetractOfFinite.cone (hM : M.IsRetractOfFinite) (hN : N.IsRetractOfFinite)
    (f : M.toDGModule ⟶ N.toDGModule) : (cone f).IsRetractOfFinite := by
  refine IsSmall.isRetractOfFinite fun P J c hc φ => ?_
  classical
  obtain ⟨s, g, hg, hgh, hgs⟩ := hN.exists_support c (toHomCycle (coneIncl f ≫ φ)).2
  have hS : P.IsCellClosed {j | c j ∈ s} := fun i j (hi : c i ∈ s) h => show c j ∈ s from
    (hc i j h).symm ▸ hi
  let q := quotientMap hS
  have hq : (toHomCycle q).1.comp g = 0 := AddMonoidHom.ext fun x =>
    Finsupp.ext fun j => hgs x j.1 j.2
  obtain ⟨π, hπ⟩ := exists_coneProj f
  obtain ⟨w, hw⟩ := hπ _ 0 (mapClass (φ ≫ q)) <| by
    have h := comp_boundary_right (l := 0) (zero_add 0) (toHomCycle q).2 hgh
    rw [AddMonoidHom.comp_sub, hq, sub_zero] at h
    exact (QuotientAddGroup.eq_zero_iff _).2 h
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨a, b, hba, -⟩ := exists_shiftCycles M 1
  obtain ⟨s', w', hw', hww', hws'⟩ := hM.exists_support (fun j : {j // j ∉ {j | c j ∈ s}} => c j.1)
    (comp_mem_homCycles (l := 1) (add_zero 1) w.2 b.2)
  have haπ := comp_mem_homCycles (l := -1) (zero_add (-1)) a.2 (toHomCycle π).2
  have hγ' := comp_mem_homCycles (neg_add_cancel 1) hw' haπ
  obtain ⟨γ, hγ⟩ := exists_toHomCycle hγ'.1 hγ'.2
  obtain ⟨φ', hφ, hφq⟩ := exists_lift_of_quotient hS φ γ <| by
    have h₁ := comp_boundary_left (neg_add_cancel 1) hww' haπ
    have h₂ : w.1.comp (toHomCycle π).1 - (toHomCycle (φ ≫ q)).1 ∈ _ :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hw)
    have hγ : (toHomCycle γ).1 = w'.comp (a.1.comp (toHomCycle π).1) := AddMonoidHom.ext hγ
    have hba : b.1.comp a.1 = AddMonoidHom.id _ := AddMonoidHom.ext hba
    rw [AddMonoidHom.sub_comp, AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc _ _ b.1, hba,
      AddMonoidHom.id_comp, ← hγ] at h₁
    have h := sub_mem h₁ h₂
    rwa [sub_sub_sub_cancel_left] at h
  refine ⟨s ∪ s', φ', hφ, fun x i hi => ?_⟩
  have hs : c i ∉ s := fun h => hi (Finset.mem_union_left _ h)
  have h : combMap (φ' ≫ q) x ⟨i, hs⟩ = 0 := by
    rw [hφq]
    refine (congrArg (fun y : {j // j ∉ {j | c j ∈ s}} →₀ A.carrier => y ⟨i, hs⟩) (hγ x)).trans ?_
    exact hws' _ _ fun h => hi (Finset.mem_union_right _ h)
  exact h

/-- A retract up to homotopy of a retract of a finite module is one. -/
theorem IsRetractOfFinite.of_isHomotopicTo (hQ : Q.IsRetractOfFinite)
    (i : F.toDGModule ⟶ Q.toDGModule) (r : Q.toDGModule ⟶ F.toDGModule)
    (h : IsHomotopicTo (i ≫ r) (𝟙 _)) : F.IsRetractOfFinite := by
  refine IsSmall.isRetractOfFinite fun P J c hc f => ?_
  obtain ⟨s, g, hg, hgs⟩ := hQ.isSmall P J c hc (r ≫ f)
  refine ⟨s, i ≫ g, ?_, fun x => hgs _⟩
  have h₁ := (h.comp f).symm
  rw [Category.id_comp, Category.assoc] at h₁
  exact h₁.trans (comp_boundary_left (l := 0) (add_zero 0) hg (toHomCycle i).2)

/-- A module on finitely many generators, at least one, is the cone of a map from a free module of
rank one to a module on fewer generators. -/
theorem exists_cone_retraction (F : SemifreeModule A) [Finite F.basis] [Nonempty F.basis] :
    ∃ (K : SemifreeModule A) (n : ℤ)
      (f : (free A fun _ : PUnit.{u + 1} => n).toDGModule ⟶ K.toDGModule)
      (i : F.toDGModule ⟶ (cone f).toDGModule) (r : (cone f).toDGModule ⟶ F.toDGModule),
      Finite K.basis ∧ Nat.card K.basis < Nat.card F.basis ∧ i ≫ r = 𝟙 _ := by
  classical
  obtain ⟨c, hc⟩ := Finite.exists_max F.rank
  have hno (i) : F.differential i c = 0 := by
    by_contra h
    exact (F.rank_lt i c h).not_ge (hc i)
  have hS : F.IsCellClosed {i | i ≠ c} := fun i j _ hd hj => hd (hj ▸ hno i)
  let K := F.cellSub _ hS
  let b : K.basis →₀ A.carrier := (F.differential c).subtypeDomain (· ∈ {i | i ≠ c})
  have hb : Finsupp.mapDomain (cellVal hS) b = F.differential c := Finsupp.ext fun j => by
    by_cases hj : j = c
    · subst hj
      rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => i.2 hi, hno]
    · exact Finsupp.mapDomain_apply Subtype.val_injective b (⟨j, hj⟩ : {i | i ≠ c})
  have hbd : extendD A K.differential b = 0 := Finsupp.mapDomain_injective Subtype.val_injective <|
    (extendD_mapDomain (cellVal hS) K.differential F.differential (differential_cellVal hS)
      b).symm.trans ((congrArg _ hb).trans
        ((F.differential_sq c).trans Finsupp.mapDomain_zero.symm))
  let L := free A fun _ : PUnit.{u + 1} => F.degree c - 1
  let f : L.toDGModule ⟶ K.toDGModule :=
    L.lift (fun _ => b) (fun _ j => F.differential_mem c j.1) fun _ => hbd.trans (map_zero _).symm
  have hf (i) : genValue f i = b := L.lift_gen _ _ _ i
  let g : K.basis ⊕ PUnit.{u + 1} → F.basis := Sum.elim (cellVal hS) fun _ => c
  have hg : Function.Bijective g := by
    refine ⟨Subtype.val_injective.sumElim (fun _ _ _ => rfl) fun a _ => a.2, fun j => ?_⟩
    by_cases hj : j = c
    · exact ⟨.inr ⟨⟩, hj.symm⟩
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
  have hgl (x : K.basis →₀ A.carrier) : Finsupp.mapDomain g (Finsupp.mapDomain Sum.inl x) =
      Finsupp.mapDomain (cellVal hS) x := Finsupp.mapDomain_comp.symm
  have hd (p) : F.differential (g p) = Finsupp.mapDomain g ((cone f).differential p) := by
    rcases p with i | i
    · exact (differential_cellVal hS i).trans (hgl _).symm
    · refine hb.symm.trans ((hgl b).symm.trans (congrArg (Finsupp.mapDomain g) ?_))
      exact (sub_zero _).symm.trans (congrArg₂ (· - ·)
        (congrArg (Finsupp.mapDomain Sum.inl) (hf i).symm) (map_zero (coneShift (M := L))).symm)
  have hdeg (p) : F.degree (g p) = (cone f).degree p := by
    rcases p with i | i
    exacts [rfl, (sub_add_cancel _ _).symm]
  let e := Equiv.ofBijective g hg
  have he (x : F.basis →₀ A.carrier) : Finsupp.mapDomain g (Finsupp.mapDomain e.symm x) = x := by
    rw [← Finsupp.mapDomain_comp, show g ∘ e.symm = id from funext e.apply_symm_apply,
      Finsupp.mapDomain_id]
  refine ⟨K, _, f, mapBasis (M := F) (M' := cone f) e.symm (fun j => ?_) fun j => ?_,
    mapBasis (M := cone f) (M' := F) g hdeg hd, Subtype.finite,
      Finite.card_subtype_lt (x := c) fun h => h rfl, F.hom_ext fun j => ?_⟩
  · exact (hdeg (e.symm j)).symm.trans (congrArg F.degree (e.apply_symm_apply j))
  · exact Finsupp.mapDomain_injective hg.1 ((hd (e.symm j)).symm.trans
      ((congrArg F.differential (e.apply_symm_apply j)).trans (he _).symm))
  · exact (congrArg (mapBasis (M := cone f) (M' := F) g hdeg hd).toLinearMap
      (mapBasis_apply (M := F) (M' := cone f) e.symm _ _ _)).trans
        ((mapBasis_apply (M := cone f) (M' := F) g hdeg hd _).trans (he _))

/-- A module on finitely many generators is a retract of one. -/
theorem isRetractOfFinite (F : SemifreeModule A) [Finite F.basis] : F.IsRetractOfFinite :=
  ⟨F, ‹_›, _, (toHomCycle (𝟙 _)).2, _, (toHomCycle (𝟙 _)).2, IsHomotopicTo.refl (𝟙 F.toDGModule)⟩

/-- The retracts of finite modules are the smallest class of semifree modules that holds the shifts
of the algebra and is closed under cones and retracts up to homotopy. -/
theorem isRetractOfFinite_iff_forall (F : SemifreeModule A) : F.IsRetractOfFinite ↔
    ∀ C : SemifreeModule A → Prop, (∀ n : ℤ, C (free A fun _ : PUnit.{u + 1} => n)) →
      (∀ (M N : SemifreeModule A) (f : M.toDGModule ⟶ N.toDGModule), C M → C N → C (cone f)) →
      (∀ (M N : SemifreeModule A) (i : M.toDGModule ⟶ N.toDGModule)
        (r : N.toDGModule ⟶ M.toDGModule), IsHomotopicTo (i ≫ r) (𝟙 _) → C N → C M) → C F := by
  refine ⟨fun hF C hfree hcone hretract => ?_, fun h => h _ (fun n => ?_)
    (fun M N f hM hN => hM.cone hN f) fun M N i r h hN => hN.of_isHomotopicTo i r h⟩
  · obtain ⟨P, hP, i, hi, r, hr, h⟩ := hF
    obtain ⟨i', hi'⟩ := exists_toHomCycle hi.1 hi.2
    obtain ⟨r', hr'⟩ := exists_toHomCycle hr.1 hr.2
    obtain rfl : (toHomCycle i').1 = i := AddMonoidHom.ext hi'
    obtain rfl : (toHomCycle r').1 = r := AddMonoidHom.ext hr'
    refine hretract _ _ i' r' (IsHomotopicTo.symm h) ?_
    clear h hr' hi' hr hi r' i'
    induction hn : Nat.card P.basis using Nat.strong_induction_on generalizing P with
    | _ n ih =>
      cases isEmpty_or_nonempty P.basis with
      | inl _ =>
        have e : (0 : P.toDGModule ⟶ (free A fun _ : PUnit.{u + 1} => (0 : ℤ)).toDGModule) ≫ 0 =
          𝟙 _ := P.hom_ext fun i => isEmptyElim i
        exact hretract _ _ 0 0 (e ▸ .refl _) (hfree 0)
      | inr _ =>
        obtain ⟨K, m, f, i, r, hK, hlt, hir⟩ := exists_cone_retraction P
        exact hretract _ _ i r (hir ▸ .refl _) (hcone _ _ f (hfree m) (ih _ (hn ▸ hlt) K hK rfl))
  · have : Finite (free A fun _ : PUnit.{u + 1} => n).basis := inferInstanceAs (Finite PUnit)
    exact isRetractOfFinite _

end SemifreeModule

namespace DGModule

variable {M N : DGModule A} {F Q : SemifreeModule A}

/-- Homotopic maps have homotopic composites with a map before them. -/
theorem IsHomotopicTo.precomp {M N P : DGModule A} {f g : N ⟶ P} (h : IsHomotopicTo f g)
    (i : M ⟶ N) : IsHomotopicTo (i ≫ f) (i ≫ g) :=
  comp_boundary_left (l := 0) (add_zero 0) h (toHomCycle i).2

/-- A map out of a semifree module lifts along a quasi-isomorphism, up to homotopy. -/
theorem exists_comp_isHomotopicTo {p : M ⟶ N} (hp : quasiIsomorphisms A p)
    (f : F.toDGModule ⟶ N) : ∃ g : F.toDGModule ⟶ M, IsHomotopicTo (g ≫ p) f := by
  have hp := isQuasiIsoMap_of_homology (toHomCycle p) (fun n => (hp n).1) fun n => (hp n).2
  obtain ⟨g, hg⟩ := (SemifreeModule.homComp_bijective (F := F) hp 0).2 (homClass (toHomCycle f))
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨g', hg'⟩ := exists_toHomCycle g.2.1 g.2.2
  obtain rfl : toHomCycle g' = g := Subtype.ext (AddMonoidHom.ext hg')
  exact ⟨g', AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hg)⟩

/-- Maps out of a semifree module are homotopic if their composites with a quasi-isomorphism are. -/
theorem isHomotopicTo_of_comp {p : M ⟶ N} (hp : quasiIsomorphisms A p)
    {g g' : F.toDGModule ⟶ M} (h : IsHomotopicTo (g ≫ p) (g' ≫ p)) : IsHomotopicTo g g' := by
  have hp := isQuasiIsoMap_of_homology (toHomCycle p) (fun n => (hp n).1) fun n => (hp n).2
  have e : homClass (toHomCycle g) = homClass (toHomCycle g') :=
    (SemifreeModule.homComp_bijective (F := F) hp 0).1 (QuotientAddGroup.eq_iff_sub_mem.2 h)
  exact AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 e)

/-- A semifree resolution is a quasi-isomorphism from a semifree module. -/
theorem isSemifreeResolution_iff :
    IsSemifreeResolution Q M ↔ ∃ f : Q.toDGModule ⟶ M, quasiIsomorphisms A f := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg⟩ := exists_toHomCycle hf.1 hf.2
    obtain rfl : (toHomCycle g).1 = f := AddMonoidHom.ext hg
    exact ⟨g, fun n => ⟨fun y hy => let ⟨x, hx, e⟩ := (h n).1 y hy
      ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 e⟩, (h n).2⟩⟩
  · rintro ⟨f, h⟩
    exact ⟨_, (toHomCycle f).2, fun n => ⟨fun y hy => let ⟨x, hx, e⟩ := (h n).1 y hy
      ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.2 e⟩, (h n).2⟩⟩

/-- If `M` is a retract of `N` up to homotopy and a semifree resolution of `N` is a retract of a
finite module, so is every semifree resolution of `M`. -/
theorem isRetractOfFinite_of_retract {a : F.toDGModule ⟶ M} (ha : quasiIsomorphisms A a)
    {b : Q.toDGModule ⟶ N} (hb : quasiIsomorphisms A b) {i : M ⟶ N} {r : N ⟶ M}
    (h : IsHomotopicTo (i ≫ r) (𝟙 M)) (hQ : Q.IsRetractOfFinite) : F.IsRetractOfFinite := by
  obtain ⟨i', hi⟩ := exists_comp_isHomotopicTo hb (a ≫ i)
  obtain ⟨r', hr⟩ := exists_comp_isHomotopicTo ha (b ≫ r)
  refine hQ.of_isHomotopicTo i' r' (isHomotopicTo_of_comp ha ?_)
  simpa using (hr.precomp i').trans (by simpa using (hi.comp r).trans (by simpa using h.precomp a))

/-- A dg module is perfect if and only if a given semifree resolution of it is a retract of a finite
module. -/
theorem isPerfect_iff_of_resolution {a : F.toDGModule ⟶ M} (ha : quasiIsomorphisms A a) :
    M.IsPerfect ↔ F.IsRetractOfFinite := by
  refine ⟨fun ⟨Q, hQ, h⟩ => ?_, fun h => ⟨F, isSemifreeResolution_iff.2 ⟨a, ha⟩, h⟩⟩
  obtain ⟨b, hb⟩ := isSemifreeResolution_iff.1 hQ
  exact isRetractOfFinite_of_retract (i := 𝟙 M) (r := 𝟙 M) ha hb
    ((Category.comp_id (𝟙 M)).symm ▸ IsHomotopicTo.refl _) h

/-- Every dg module has a semifree resolution. -/
theorem exists_resolution (M : DGModule A) :
    ∃ (F : SemifreeModule A) (a : F.toDGModule ⟶ M), quasiIsomorphisms A a :=
  let ⟨F, a, ha⟩ := exists_semifree_resolution M
  ⟨F, a, ha.quasiIsomorphisms⟩

/-- Quasi-isomorphic modules are perfect together. -/
theorem isPerfect_iff_of_quasiIso {f : M ⟶ N} (hf : quasiIsomorphisms A f) :
    M.IsPerfect ↔ N.IsPerfect := by
  obtain ⟨F, a, ha⟩ := exists_resolution M
  rw [isPerfect_iff_of_resolution ha,
    isPerfect_iff_of_resolution ((quasiIsomorphisms A).comp_mem a f ha hf)]

/-- A retract up to homotopy of a perfect module is perfect. -/
theorem IsPerfect.of_retract (hN : N.IsPerfect) {i : M ⟶ N} {r : N ⟶ M}
    (h : IsHomotopicTo (i ≫ r) (𝟙 M)) : M.IsPerfect := by
  obtain ⟨F, a, ha⟩ := exists_resolution M
  obtain ⟨Q, b, hb⟩ := exists_resolution N
  exact (isPerfect_iff_of_resolution ha).2
    (isRetractOfFinite_of_retract ha hb h ((isPerfect_iff_of_resolution hb).1 hN))

/-- The perfect modules are the smallest class of modules that holds the shifts of the algebra and
is closed under quasi-isomorphisms, cones and retracts up to homotopy. -/
theorem isPerfect_iff_forall (M : DGModule A) : M.IsPerfect ↔
    ∀ C : DGModule A → Prop,
      (∀ n : ℤ, C (SemifreeModule.free A fun _ : PUnit.{u + 1} => n).toDGModule) →
      (∀ (M N : DGModule A) (f : M ⟶ N), quasiIsomorphisms A f → (C M ↔ C N)) →
      (∀ (M N : SemifreeModule A) (f : M.toDGModule ⟶ N.toDGModule), C M.toDGModule →
        C N.toDGModule → C (SemifreeModule.cone f).toDGModule) →
      (∀ (M N : DGModule A) (i : M ⟶ N) (r : N ⟶ M), IsHomotopicTo (i ≫ r) (𝟙 _) → C N → C M) →
      C M := by
  have hself (F : SemifreeModule A) : F.toDGModule.IsPerfect ↔ F.IsRetractOfFinite :=
    isPerfect_iff_of_resolution (a := 𝟙 _) fun n =>
      ⟨fun y hy => ⟨y, hy, by simp [zero_mem]⟩, fun _ _ h => h⟩
  refine ⟨fun hM C hfree hquasi hcone hretract => ?_, fun h => h _ (fun n => (hself _).2 ?_)
    (fun _ _ _ => isPerfect_iff_of_quasiIso)
      (fun M N f hM hN => (hself _).2 (((hself M).1 hM).cone ((hself N).1 hN) f))
        fun _ _ _ _ h hN => hN.of_retract h⟩
  · obtain ⟨F, a, ha⟩ := exists_resolution M
    exact (hquasi _ _ a ha).1 (F.isRetractOfFinite_iff_forall.1
      ((isPerfect_iff_of_resolution ha).1 hM) (fun F => C F.toDGModule) hfree hcone
        fun M N i r => hretract _ _ i r)
  · have : Finite (SemifreeModule.free A fun _ : PUnit.{u + 1} => n).basis :=
      inferInstanceAs (Finite PUnit)
    exact SemifreeModule.isRetractOfFinite _

end DGModule

end DerivedGeometry
