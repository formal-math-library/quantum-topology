import Canon.DerivedGeometry.DG.Kernel
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.SupportConditions.CofibreClosed

/-!
# Cones of maps of resolutions

If a map of semifree modules lies up to homotopy over an injection of dg modules, its cone
resolves the cokernel.  A class closed under cofibres which contains a resolution of the cokernel
therefore contains the cone.

## Main results

* `DerivedGeometry.DGModule.quasiIsomorphisms_of_homotopic`;
* `DerivedGeometry.SemifreeModule.IsCofibreClosed.cone_of_shortExact`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open DGModule (quasiIsomorphisms homClass homCycleOfHom homD)

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}

/-- A map homotopic to a quasi-isomorphism is a quasi-isomorphism. -/
theorem DGModule.quasiIsomorphisms_of_homotopic {M N : DGModule A} {f g : M ⟶ N}
    (hf : quasiIsomorphisms A f) (h : homClass (homCycleOfHom f) = homClass (homCycleOfHom g)) :
    quasiIsomorphisms A g := by
  obtain ⟨H, hH, hd⟩ := (DGModule.homClass_eq_zero_iff (homCycleOfHom f - homCycleOfHom g)).1
    (show homClass (homCycleOfHom f) - homClass (homCycleOfHom g) = 0 from sub_eq_zero.2 h)
  intro n
  have key : ∀ x ∈ M.cycles n, f.toLinearMap x - g.toLinearMap x ∈ N.boundaries n := fun x hx => by
    refine ⟨H x, ?_, ?_⟩
    · simpa using hH.1 hx.1
    · have e : homD M N (0 + 1) H x = f.toLinearMap x - g.toLinearMap x := DFunLike.congr_fun hd x
      rw [DGModule.homD_apply, show M.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at e
      exact e
  refine ⟨fun y hy => ?_, fun x hx hb => (hf n).2 x hx ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (hf n).1 y hy
    refine ⟨x, hx, ?_⟩
    have := sub_mem hxy (key x hx)
    rwa [show f.toLinearMap x - y - (f.toLinearMap x - g.toLinearMap x) = g.toLinearMap x - y by
      abel] at this
  · have := add_mem (key x hx) hb
    rwa [sub_add_cancel] at this

namespace SemifreeModule

/-- A map out of `K` can be moved by a homotopy to agree on cells with a map homotopic to it. -/
theorem exists_homotopic_extension {L K : SemifreeModule A} {B : DGModule A}
    {h : L.basis → K.basis} (hinj : Function.Injective h)
    (hdeg : ∀ i, K.degree (h i) = L.degree i)
    (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
    (b : K.toDGModule ⟶ B) (a : L.toDGModule ⟶ B)
    (hab : homClass (homCycleOfHom (mapBasis h hdeg hδ ≫ b)) = homClass (homCycleOfHom a)) :
    ∃ b' : K.toDGModule ⟶ B, mapBasis h hdeg hδ ≫ b' = a ∧
      homClass (homCycleOfHom b) = homClass (homCycleOfHom b') := by
  classical
  obtain ⟨H, hH, hd⟩ := (DGModule.homClass_eq_zero_iff
      (homCycleOfHom (mapBasis h hdeg hδ ≫ b) - homCycleOfHom a)).1
    (show homClass (homCycleOfHom (mapBasis h hdeg hδ ≫ b)) - homClass (homCycleOfHom a) = 0
      from sub_eq_zero.2 hab)
  rw [zero_add] at hH hd
  let v : K.basis → B.carrier := Function.extend h (fun l => H (L.gen l).val) 0
  have hv : ∀ j, v j ∈ B.deg (K.degree j + 1) := fun j => by
    by_cases hj : ∃ l, h l = j
    · obtain ⟨l, rfl⟩ := hj
      rw [show v (h l) = H (L.gen l).val from hinj.extend_apply _ _ l, hdeg]
      exact hH.1 (L.gen_mem l)
    · rw [show v j = 0 from Function.extend_apply' _ _ _ hj]
      exact zero_mem _
  have hmem := extendDeg_mem 1 hv
  let c := homCycleOfHom b - ⟨homD K.toDGModule B 1 (K.extendDeg 1 v),
    DGModule.homD_one_mem_homCycles hmem⟩
  let b' : K.toDGModule ⟶ B :=
    ⟨{ toFun := c.1
       map_add' := map_add c.1
       map_smul' := DGModule.gradedHom_zero_smul c.2.1 },
      fun {n x} hx => by simpa using c.2.1.1 hx,
      fun (x : K.toDGModule.carrier) =>
        DGModule.map_d_eq c x⟩
  refine ⟨b', L.hom_ext fun l => ?_, ?_⟩
  · have e : homD L.toDGModule B 1 H (L.gen l).val =
        (mapBasis h hdeg hδ ≫ b).toLinearMap (L.gen l).val - a.toLinearMap (L.gen l).val :=
      DFunLike.congr_fun hd _
    have hHx : ∀ y : L.basis →₀ A.carrier,
        K.extendDeg 1 v (Finsupp.mapDomain h y) = H y := fun y => by
      refine Eq.trans ?_ (apply_congr hH (extendDeg_mem 1 fun j => hH.1 (L.gen_mem j)) y
        fun j _ => (extendDeg_gen 1 (fun j => H (L.gen j).val) j).symm).symm
      induction y using Finsupp.induction_linear with
      | zero =>
        rw [Finsupp.mapDomain_zero]
        exact (map_zero (K.extendDeg 1 v)).trans (map_zero _).symm
      | add y z hy hz =>
        rw [Finsupp.mapDomain_add]
        exact (map_add (K.extendDeg 1 v) _ _).trans ((congrArg₂ (· + ·) hy hz).trans
          (map_add _ _ _).symm)
      | single j s =>
        rw [Finsupp.mapDomain_single, extendDeg_single, extendDeg_single,
          show v (h j) = H (L.gen j).val from hinj.extend_apply _ _ j]
    rw [DGModule.homD_apply, L.d_gen] at e
    rw [DGModule.comp_apply, mapBasis_gen]
    show b.toLinearMap (K.gen (h l)).val - homD K.toDGModule B 1 (K.extendDeg 1 v) (K.gen (h l)).val
      = a.toLinearMap (L.gen l).val
    rw [DGModule.homD_apply, extendDeg_gen, show v (h l) = H (L.gen l).val from
      hinj.extend_apply _ _ l, K.d_gen, hδ, hHx, e, DGModule.comp_apply, mapBasis_gen]
    abel
  · have hc : homClass ⟨homD K.toDGModule B 1 (K.extendDeg 1 v),
        DGModule.homD_one_mem_homCycles hmem⟩ = 0 :=
      (DGModule.homClass_eq_zero_iff _).2 ⟨K.extendDeg 1 v, by simpa using hmem, rfl⟩
    rw [show homCycleOfHom b' = c from Subtype.ext (AddMonoidHom.ext fun _ => rfl)]
    exact (sub_eq_self.2 hc).symm

namespace IsCofibreClosed

variable {Q : SemifreeModule A → Prop} (hQ : IsCofibreClosed Q)
include hQ

/-- **The cone of a map lying over an injection is in the class with a resolution of the
cokernel.** -/
theorem cone_of_shortExact {A' B' C' : DGModule A} {φ : A' ⟶ B'} {ψ : B' ⟶ C'}
    (hφ : Function.Injective φ.toLinearMap) (hφψ : φ ≫ ψ = 0)
    (hψ : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, ψ.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, ψ.toLinearMap y = 0 → ∃ x ∈ A'.deg n, φ.toLinearMap x = y)
    {L N P' : SemifreeModule A} (f : L.toDGModule ⟶ N.toDGModule) {a : L.toDGModule ⟶ A'}
    {b : N.toDGModule ⟶ B'} {c : P'.toDGModule ⟶ C'} (ha : quasiIsomorphisms A a)
    (hb : quasiIsomorphisms A b) (hc : quasiIsomorphisms A c)
    (hfab : homClass (homCycleOfHom (f ≫ b)) = homClass (homCycleOfHom (a ≫ φ))) :
    Q P' → Q (cone f) := by
  obtain ⟨K, h, hinj, hdeg, hδ, h', -, hdeg', hδ', r, hr, -, hr', p, e, hq⟩ :=
    exists_cylinder_ends f
  obtain ⟨β, hβ, hββ⟩ := exists_homotopic_extension hinj hdeg hδ (r ≫ b) (a ≫ φ)
    (by rwa [← Category.assoc, hr])
  have hK : quasiIsomorphisms A β :=
    DGModule.quasiIsomorphisms_of_homotopic ((quasiIsomorphisms A).comp_mem _ _ hr' hb) hββ
  obtain ⟨χ, hχ, -⟩ := hq.existsUnique_desc (β ≫ ψ) (by
    rw [← Category.assoc, hβ, Category.assoc, hφψ, Limits.comp_zero])
  exact (hQ.iff_of_resolutions (quasiIsomorphisms_desc hq hφ hφψ hψ hex ha hK hβ hχ) hc).2

end IsCofibreClosed

end SemifreeModule

end DerivedGeometry
