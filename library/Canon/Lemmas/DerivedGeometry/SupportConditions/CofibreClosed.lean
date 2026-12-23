import Canon.Lemmas.DerivedGeometry.DGModule.CellPushoutQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionLift

/-!
# Classes of semifree modules closed under cofibres

A class of semifree modules is closed under cofibres when it is invariant under quasi-isomorphisms
and holds of the third term of a quotient by cells as soon as it holds of the other two.  These
are the classes that are triangulated subcategories, stated without the triangulated structure.
Resolutions of the terms of a short exact sequence of dg modules then satisfy two out of three.

## Main results

* `DerivedGeometry.SemifreeModule.IsCofibreClosed`: the closure conditions.
* `DerivedGeometry.SemifreeModule.IsCofibreClosed.iff_of_resolutions`: resolutions of one module.
* `DerivedGeometry.SemifreeModule.IsCofibreClosed.of_shortExact`: short exact sequences.
* `DerivedGeometry.SemifreeModule.exists_common_extension`: a quasi-isomorphism is a zigzag of
  inclusions of cells with acyclic quotients.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule (quasiIsomorphisms)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A class of semifree modules invariant under quasi-isomorphisms in which, in a quotient by
cells, any two terms bring the third, and which is not empty. -/
structure IsCofibreClosed (Q : SemifreeModule A → Prop) : Prop where
  quasiIso : ∀ {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule),
    quasiIsomorphisms A f → (Q M ↔ Q N)
  middle : ∀ {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis},
    IsCellQuotient i q h e → Q L → Q P → Q K
  quotient : ∀ {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis},
    IsCellQuotient i q h e → Q L → Q K → Q P
  sub : ∀ {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis},
    IsCellQuotient i q h e → Q K → Q P → Q L
  nonempty : ∃ M, Q M

/-- An inclusion of cells that is a quasi-isomorphism has an acyclic quotient. -/
theorem IsCellQuotient.homologyVanishes_of_quasiIso {L K P : SemifreeModule A}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
    {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) (hi : quasiIsomorphisms A i) (n : ℤ) :
    P.toDGModule.HomologyVanishes n :=
  hq.homologyVanishes_of_bijOn (hi n).1 (hi (n - 1)).2

/-- A quasi-isomorphism of semifree modules is a zigzag of two inclusions of cells with acyclic
quotients. -/
theorem exists_common_extension {L N : SemifreeModule A} (g : L.toDGModule ⟶ N.toDGModule)
    (hg : quasiIsomorphisms A g) :
    ∃ (K P P' : SemifreeModule A) (i : L.toDGModule ⟶ K.toDGModule)
      (j : N.toDGModule ⟶ K.toDGModule) (q : K.toDGModule ⟶ P.toDGModule)
      (q' : K.toDGModule ⟶ P'.toDGModule) (h : L.basis → K.basis) (h' : N.basis → K.basis)
      (e : P.basis → K.basis) (e' : P'.basis → K.basis),
      IsCellQuotient i q h e ∧ IsCellQuotient j q' h' e' ∧
        (∀ n, P.toDGModule.HomologyVanishes n) ∧ ∀ n, P'.toDGModule.HomologyVanishes n := by
  obtain ⟨K, h, hinj, hdeg, hδ, h', hinj', hdeg', hδ', r, hi, hj, hr, -⟩ :=
    exists_cylinder_ends g
  obtain ⟨P, q, e, hq⟩ := exists_cellQuotient h hinj hdeg hδ
  obtain ⟨P', q', e', hq'⟩ := exists_cellQuotient h' hinj' hdeg' hδ'
  refine ⟨K, P, P', _, _, q, q', h, h', e, e', hq, hq', hq.homologyVanishes_of_quasiIso ?_,
    hq'.homologyVanishes_of_quasiIso ?_⟩
  · exact (quasiIsomorphisms A).of_postcomp _ r hr (hi ▸ hg)
  · exact (quasiIsomorphisms A).of_postcomp _ r hr
      (hj ▸ DGModule.quasiIsomorphisms_of_bijective (f := 𝟙 N.toDGModule) Function.bijective_id
        fun _ y hy => ⟨y, hy, rfl⟩)

/-- A map out of a quotient by cells induced from resolutions of the first two terms of a short
exact sequence resolves the third. -/
theorem quasiIsomorphisms_desc {A' B' C' : DGModule A} {f : A' ⟶ B'} {g : B' ⟶ C'}
    {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule}
    {h : L.basis → K.basis} {e : P.basis → K.basis} (hq : IsCellQuotient i q h e)
    (hf : Function.Injective f.toLinearMap) (hfg : f ≫ g = 0)
    (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, g.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f.toLinearMap x = y)
    {a : L.toDGModule ⟶ A'} {b : K.toDGModule ⟶ B'} {φ : P.toDGModule ⟶ C'}
    (ha : quasiIsomorphisms A a) (hb : quasiIsomorphisms A b) (hi : i ≫ b = a ≫ f)
    (hφ : q ≫ φ = b ≫ g) : quasiIsomorphisms A φ := by
  let Z : SemifreeModule A := sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule A)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have : Subsingleton Z.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (Z.basis →₀ A.carrier))
  exact DGModule.quasiIsomorphisms_of_shortExact
    (w := (0 : L.toDGModule ⟶ Z.toDGModule)) (t := (0 : Z.toDGModule ⟶ P.toDGModule)) (s := q)
    (by rw [Limits.comp_zero, hq.incl_comp_proj])
    (fun x y hxy => hq.incl_injective hxy) (fun x y _ => Subsingleton.elim x y)
    (fun n p hp => ⟨0, zero_mem _, Exists.elim (hq.exists_proj_eq hp) fun x hx =>
      ⟨x, hx.1, by rw [map_zero, zero_add, hx.2]⟩⟩)
    (fun n x hx ω hω => hq.exists_eq_incl_apply (by rw [← hω, DGModule.zero_apply]) hx)
    (fun n x _ => Subsingleton.elim 0 x ▸ zero_mem _)
    ha hb hf hfg hg hex hi hφ Limits.zero_comp

namespace IsCofibreClosed

variable {Q : SemifreeModule A → Prop} (hQ : IsCofibreClosed Q)
include hQ

/-- Resolutions of one module are in the class together. -/
theorem iff_of_resolutions {M : DGModule A} {L L' : SemifreeModule A} {a : L.toDGModule ⟶ M}
    {a' : L'.toDGModule ⟶ M} (ha : quasiIsomorphisms A a) (ha' : quasiIsomorphisms A a') :
    Q L ↔ Q L' := by
  obtain ⟨T, l, l', hl, hl'⟩ := DGModule.exists_quasiIso_zigzag ha ha'
  exact (hQ.quasiIso l hl).trans (hQ.quasiIso l' hl').symm

/-- An acyclic module is in the class. -/
theorem of_acyclic {P : SemifreeModule A} (hP : ∀ n, P.toDGModule.HomologyVanishes n) : Q P := by
  obtain ⟨M, hM⟩ := hQ.nonempty
  obtain ⟨K, P₁, i, q, h, e, r, hq, hir, hr⟩ := exists_cylinder_quotient (𝟙 M.toDGModule)
  have hi : quasiIsomorphisms A i := (quasiIsomorphisms A).of_postcomp _ r hr
    (hir ▸ DGModule.quasiIsomorphisms_of_bijective (f := 𝟙 M.toDGModule) Function.bijective_id
      fun _ y hy => ⟨y, hy, rfl⟩)
  have hP₁ : Q P₁ := hQ.quotient hq hM ((hQ.quasiIso r hr).2 hM)
  refine (hQ.quasiIso (0 : P₁.toDGModule ⟶ P.toDGModule) fun n => ⟨fun y hy => ?_, fun x hx _ =>
    hq.homologyVanishes_of_quasiIso hi n hx⟩).1 hP₁
  exact ⟨0, zero_mem _, by simpa using neg_mem (hP n hy)⟩

/-- **Resolutions of a short exact sequence of dg modules satisfy two out of three.** -/
theorem of_shortExact {A' B' C' : DGModule A} {f : A' ⟶ B'} {g : B' ⟶ C'}
    (hf : Function.Injective f.toLinearMap) (hfg : f ≫ g = 0)
    (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, g.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f.toLinearMap x = y)
    {L N P' : SemifreeModule A} {a : L.toDGModule ⟶ A'} {b : N.toDGModule ⟶ B'}
    {c : P'.toDGModule ⟶ C'} (ha : quasiIsomorphisms A a) (hb : quasiIsomorphisms A b)
    (hc : quasiIsomorphisms A c) :
    (Q L → Q N → Q P') ∧ (Q L → Q P' → Q N) ∧ (Q N → Q P' → Q L) := by
  obtain ⟨T, π, hπ⟩ := DGModule.exists_semifree_resolution B'
  obtain ⟨l, hl⟩ := hπ.exists_lift (a ≫ f)
  obtain ⟨K, P, i, q, h, e, r, hq, hr, hr'⟩ := exists_cylinder_quotient l
  have hK : quasiIsomorphisms A (r ≫ π) :=
    (quasiIsomorphisms A).comp_mem _ _ hr' hπ.quasiIsomorphisms
  have hi : i ≫ r ≫ π = a ≫ f := by rw [← Category.assoc, hr, hl]
  obtain ⟨φ, hφ, -⟩ := hq.existsUnique_desc ((r ≫ π) ≫ g) (by
    rw [← Category.assoc, hi, Category.assoc, hfg, Limits.comp_zero])
  have hP : quasiIsomorphisms A φ := quasiIsomorphisms_desc hq hf hfg hg hex ha hK hi hφ
  have eN : Q K ↔ Q N := hQ.iff_of_resolutions hK hb
  have eP : Q P ↔ Q P' := hQ.iff_of_resolutions hP hc
  exact ⟨fun hL hN => eP.1 (hQ.quotient hq hL (eN.2 hN)),
    fun hL hP' => eN.1 (hQ.middle hq hL (eP.2 hP')),
    fun hN hP' => hQ.sub hq (eN.2 hN) (eP.2 hP')⟩

end IsCofibreClosed

end DerivedGeometry.SemifreeModule
