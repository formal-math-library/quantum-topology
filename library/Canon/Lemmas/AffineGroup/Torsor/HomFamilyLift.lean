import Canon.Lemmas.AffineGroup.Torsor.HomFamily
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# The universal property of induced torsors

Maps into the torsor induced along a family of homomorphisms are maps from the given torsor along
the family.

## Main results

* `HopfAlgebra.AffineTorsor.HomOver.existsUnique_lift`: the universal property.
-/

noncomputable section

universe u

open TensorProduct WithConv RightComodule

namespace HopfAlgebra.AffineTorsor

variable {k H' H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {D D₀ : Type u} [CommRing D] [Algebra k D] [CommRing D₀] [Algebra k D₀]

/-- Points of two algebras over one point of the base are a point of the tensor product. -/
theorem exists_point_tensor {A B T : Type u} [CommRing A] [Algebra k A] [Algebra D A]
    [IsScalarTower k D A] [CommRing B] [Algebra k B] [Algebra D B] [IsScalarTower k D B]
    [CommRing T] [Algebra k T] (x : A →ₐ[k] T) (y : B →ₐ[k] T)
    (h : ∀ b, x (algebraMap D A b) = y (algebraMap D B b)) :
    ∃ w : A ⊗[D] B →ₐ[k] T, (∀ a, w (a ⊗ₜ 1) = x a) ∧ ∀ b, w (1 ⊗ₜ b) = y b := by
  let _ : Algebra D T := (x.toRingHom.comp (algebraMap D A)).toAlgebra
  have : IsScalarTower k D T := .of_algebraMap_eq fun c => by
    change algebraMap k T c = x (algebraMap D A (algebraMap k D c))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  let x' : A →ₐ[D] T := { x.toRingHom with commutes' := fun _ => rfl }
  let y' : B →ₐ[D] T := { y.toRingHom with commutes' := fun b => (h b).symm }
  exact ⟨(Algebra.TensorProduct.lift x' y' fun _ _ => Commute.all _ _).restrictScalars k,
    fun a => by simp [x'], fun a => by simp [y']⟩

/-- An element of a faithfully flat algebra that is not moved by pairs of compatible maps comes from
the base. -/
theorem exists_algebraMap_eq_of_forall {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Module.FaithfullyFlat A B] {x : B}
    (h : ∀ {T : Type u} [CommRing T] [Algebra k T] (u v : B →ₐ[k] T),
      (∀ a, u (algebraMap A B a) = v (algebraMap A B a)) → u x = v x) :
    ∃ a, algebraMap A B a = x := by
  have he := h ((Algebra.TensorProduct.includeLeft (S := A) : B →ₐ[A] B ⊗[A] B).restrictScalars k)
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) fun a => by
      change (algebraMap A B a) ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] algebraMap A B a
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
  exact ((Algebra.IsEffective.of_faithfullyFlat A B) x).1
    ((Algebra.TensorProduct.includeLeftSubRight_apply x).trans (sub_eq_zero.2 he))

/-- A map of algebras whose values come from a subalgebra factors through it. -/
theorem exists_algHom_comp_eq {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [CommRing C] [Algebra k C] {f : B →ₐ[k] C} (hf : Function.Injective f)
    (φ : A →ₐ[k] C) (h : ∀ a, ∃ b, f b = φ a) : ∃ e : A →ₐ[k] B, f.comp e = φ := by
  refine ⟨(AlgEquiv.ofInjective f hf).symm.toAlgHom.comp (φ.codRestrict f.range h),
    AlgHom.ext fun a => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply _)

/-- The pairs of points of two torsors over one point of the base are the points of an algebra into
which the functions of the first torsor descend. -/
theorem exists_pairs (U : AffineTorsor k H D) (Q : AffineTorsor k H' D) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra k W) (f : U.A →ₐ[k] W) (i : Q.A →ₐ[k] W),
      i.comp Q.baseMap = f.comp U.baseMap ∧ Function.Injective f ∧
      (∀ {T : Type u} [CommRing T] [Algebra k T] (y : U.A →ₐ[k] T) (x : Q.A →ₐ[k] T),
        x.comp Q.baseMap = y.comp U.baseMap → ∃ w : W →ₐ[k] T, w.comp f = y ∧ w.comp i = x) ∧
      ∀ z : W, (∀ {T : Type u} [CommRing T] [Algebra k T] (u v : W →ₐ[k] T),
        u.comp f = v.comp f → u z = v z) → ∃ b, f b = z := by
  have := Q.isTorsor.faithfullyFlat
  refine ⟨U.A ⊗[D] Q.A, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeLeft (S := D)).restrictScalars k,
    (Algebra.TensorProduct.includeRight (R := D) (A := U.A)).restrictScalars k,
    AlgHom.ext fun b => ?_, FaithfulSMul.algebraMap_injective U.A (U.A ⊗[D] Q.A),
    fun {T} _ _ y x h => ?_, fun z hz => ?_⟩
  · change (1 : U.A) ⊗ₜ[D] algebraMap D Q.A b = algebraMap D U.A b ⊗ₜ[D] (1 : Q.A)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
  · obtain ⟨w, hw, hw'⟩ := exists_point_tensor (D := D) y x fun b => (DFunLike.congr_fun h b).symm
    exact ⟨w, AlgHom.ext hw, AlgHom.ext hw'⟩
  · exact exists_algebraMap_eq_of_forall (k := k) (A := U.A) fun u v h =>
      hz u v (AlgHom.ext h)

/-- Over every point of the base a torsor has points in a larger algebra. -/
theorem exists_localPoint (Q : AffineTorsor k H' D) {T : Type u} [CommRing T] [Algebra k T]
    (δ : D →ₐ[k] T) : ∃ (T' : Type u) (_ : CommRing T') (_ : Algebra k T') (j : T →ₐ[k] T')
      (x : Q.A →ₐ[k] T'), Function.Injective j ∧ x.comp Q.baseMap = j.comp δ := by
  have := Q.isTorsor.faithfullyFlat
  let _ : Algebra D T := δ.toRingHom.toAlgebra
  have : IsScalarTower k D T := .of_algebraMap_eq fun c => (δ.commutes c).symm
  refine ⟨T ⊗[D] Q.A, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeLeft (S := D)).restrictScalars k,
    (Algebra.TensorProduct.includeRight (R := D) (A := T)).restrictScalars k,
    FaithfulSMul.algebraMap_injective T (T ⊗[D] Q.A), AlgHom.ext fun b => ?_⟩
  change (1 : T) ⊗ₜ[D] algebraMap D Q.A b = algebraMap D T b ⊗ₜ[D] (1 : Q.A)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]

/-- A map of the functions of torsors that commutes with the action of all points is equivariant. -/
theorem isEquivariant_of_forall_act {U₀ : AffineTorsor k H D₀} {U : AffineTorsor k H D}
    (h : U₀.A →ₐ[k] U.A) (hact : ∀ {T : Type u} [CommRing T] [Algebra k T] (y : U.A →ₐ[k] T)
      (u : Points k H T), (U.isAlgebraCoaction.act y u).comp h =
        U₀.isAlgebraCoaction.act (y.comp h) u) :
    U₀.coaction.IsEquivariant U.coaction h.toLinearMap := by
  refine IsAlgebraCoaction.isEquivariant_of_act U₀.isAlgebraCoaction U.isAlgebraCoaction ?_
  have e := hact (T := U.A ⊗[k] H) Algebra.TensorProduct.includeLeft
    (Points.ofAlgHom k H Algebra.TensorProduct.includeRight)
  rw [Points.coe_ofAlgHom] at e
  exact e

variable {χ : HomFamily k H' H D} {U : AffineTorsor k H D} {Q : AffineTorsor k H' D}
  {ψ₁ : D →ₐ[k] D} (hψ₁ : ∀ b, ψ₁ b = b) (r : HomOver χ ψ₁ U Q) {ψ : D₀ →ₐ[k] D}
  {U₀ : AffineTorsor k H D₀} (g : HomOver χ ψ U₀ Q)
include hψ₁

/-- A point of the given torsor and one of the induced torsor over one point of the base differ by
an element of the group. -/
theorem HomOver.existsUnique_act_eq {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T)
    (y : U.A →ₐ[k] T) (h : x.comp Q.baseMap = y.comp U.baseMap) :
    ∃! c : Points k H T, U.isAlgebraCoaction.act (x.comp r.toAlgHom) c = y :=
  AffineTorsor.existsUnique_act_eq U _ _ (by
    rw [← h]
    refine AlgHom.ext fun b => ?_
    exact congrArg x ((r.map_algebraMap b).trans (congrArg _ (hψ₁ b))))

/-- The image of a point of the induced torsor does not depend on the point of the given torsor by
which it is computed. -/
theorem HomOver.act_eq_act {T : Type u} [CommRing T] [Algebra k T] {x x' : Q.A →ₐ[k] T}
    {y : U.A →ₐ[k] T} (h : x.comp Q.baseMap = y.comp U.baseMap)
    (h' : x'.comp Q.baseMap = y.comp U.baseMap) {c c' : Points k H T}
    (hc : U.isAlgebraCoaction.act (x.comp r.toAlgHom) c = y)
    (hc' : U.isAlgebraCoaction.act (x'.comp r.toAlgHom) c' = y) :
    U₀.isAlgebraCoaction.act (x.comp g.toAlgHom) c =
      U₀.isAlgebraCoaction.act (x'.comp g.toAlgHom) c' := by
  obtain ⟨p, hp, -⟩ := AffineTorsor.existsUnique_act_eq Q x x' (h.trans h'.symm)
  have e : c = χ.hom (x.comp Q.baseMap) p * c' :=
    (r.existsUnique_act_eq hψ₁ x y h).unique hc (by
      rw [Units.val_mul, ← IsAlgebraCoaction.act_act, ← r.act_comp, hp, hc'])
  rw [e, Units.val_mul, ← IsAlgebraCoaction.act_act, ← g.act_comp, hp]

/-- **The universal property of the induced torsor.** -/
theorem HomOver.existsUnique_lift :
    ∃! h : Hom ψ U₀ U, r.toAlgHom.comp h.toAlgHom = g.toAlgHom := by
  obtain ⟨W, _, _, f, i, hb, hf, hW, hd⟩ := exists_pairs U Q
  obtain ⟨c, hc, -⟩ := r.existsUnique_act_eq hψ₁ i f hb
  -- the value at a pair of points
  have hφ : ∀ {T : Type u} [CommRing T] [Algebra k T] (w : W →ₐ[k] T) (c' : Points k H T),
      U.isAlgebraCoaction.act ((w.comp i).comp r.toAlgHom) c' = w.comp f →
        w.comp (U₀.isAlgebraCoaction.act (i.comp g.toAlgHom) c) =
          U₀.isAlgebraCoaction.act ((w.comp i).comp g.toAlgHom) c' := by
    intro T _ _ w c' hc'
    have e : pointsMap k H w c = c' := by
      refine (r.existsUnique_act_eq hψ₁ (w.comp i) (w.comp f) ?_).unique ?_ hc'
      · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hb]
      · rw [← hc, AlgHom.comp_assoc]
        exact (U.isAlgebraCoaction.comp_act w (i.comp r.toAlgHom) c).symm
    rw [← e, AlgHom.comp_assoc]
    exact U₀.isAlgebraCoaction.comp_act w (i.comp g.toAlgHom) c
  have hbw : ∀ {T : Type u} [CommRing T] [Algebra k T] (w : W →ₐ[k] T),
      (w.comp i).comp Q.baseMap = (w.comp f).comp U.baseMap := fun w => by
    rw [AlgHom.comp_assoc, hb, AlgHom.comp_assoc]
  obtain ⟨h, hh⟩ := exists_algHom_comp_eq hf (U₀.isAlgebraCoaction.act (i.comp g.toAlgHom) c)
    fun a => hd _ fun u v huv => by
      obtain ⟨cu, hcu, -⟩ := r.existsUnique_act_eq hψ₁ (u.comp i) (u.comp f) (hbw u)
      obtain ⟨cv, hcv, -⟩ := r.existsUnique_act_eq hψ₁ (v.comp i) (v.comp f) (hbw v)
      refine DFunLike.congr_fun ((hφ u cu hcu).trans (Eq.trans ?_ (hφ v cv hcv).symm)) a
      exact r.act_eq_act hψ₁ g (hbw u) ((hbw v).trans (by rw [huv])) hcu (hcv.trans huv.symm)
  -- the value of the map at a point
  have hval : ∀ {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T) (y : U.A →ₐ[k] T)
      (_ : x.comp Q.baseMap = y.comp U.baseMap) (c' : Points k H T),
      U.isAlgebraCoaction.act (x.comp r.toAlgHom) c' = y →
        y.comp h = U₀.isAlgebraCoaction.act (x.comp g.toAlgHom) c' := by
    intro T _ _ x y hxy c' hc'
    obtain ⟨w, rfl, rfl⟩ := hW y x hxy
    rw [AlgHom.comp_assoc, hh]
    exact hφ w c' hc'
  have hbase : ∀ {T : Type u} [CommRing T] [Algebra k T] (y : U.A →ₐ[k] T) (u : Points k H T),
      (U.isAlgebraCoaction.act y u).comp U.baseMap = y.comp U.baseMap := fun y u =>
    AlgHom.ext fun b => U.isAlgebraCoaction.act_algebraMap U.isTorsor.isInvariantOver y u b
  have hact : ∀ {T : Type u} [CommRing T] [Algebra k T] (y : U.A →ₐ[k] T) (u : Points k H T),
      (U.isAlgebraCoaction.act y u).comp h = U₀.isAlgebraCoaction.act (y.comp h) u := by
    intro T _ _ y u
    obtain ⟨T', _, _, j, x, hj, hx⟩ := exists_localPoint Q (y.comp U.baseMap)
    rw [← AlgHom.comp_assoc] at hx
    obtain ⟨c', hc', -⟩ := r.existsUnique_act_eq hψ₁ x (j.comp y) hx
    have h₁ := hval x (U.isAlgebraCoaction.act (j.comp y) (pointsMap k H j u))
      (hx.trans (hbase _ _).symm) (c' * pointsMap k H j u) (by
        rw [Units.val_mul, ← IsAlgebraCoaction.act_act, hc'])
    rw [Units.val_mul, ← IsAlgebraCoaction.act_act, ← hval x (j.comp y) hx c' hc'] at h₁
    refine AlgHom.ext fun a => hj ?_
    have h₂ := U.isAlgebraCoaction.comp_act j y u
    have h₃ := U₀.isAlgebraCoaction.comp_act j (y.comp h) u
    exact (DFunLike.congr_fun h₂ (h a)).trans
      ((DFunLike.congr_fun h₁ a).trans (DFunLike.congr_fun h₃ a).symm)
  refine ⟨⟨h, isEquivariant_of_forall_act h hact, fun b => hf ?_⟩, ?_, fun h' hh' => ?_⟩
  · refine (DFunLike.congr_fun hh _).trans ?_
    refine (U₀.isAlgebraCoaction.act_algebraMap U₀.isTorsor.isInvariantOver _ _ b).trans ?_
    exact (congrArg i (g.map_algebraMap b)).trans (DFunLike.congr_fun hb (ψ b))
  · refine (hval (AlgHom.id k Q.A) r.toAlgHom ?_ 1 ?_).trans ?_
    · exact AlgHom.ext fun b => ((r.map_algebraMap b).trans (congrArg _ (hψ₁ b))).symm
    · exact IsAlgebraCoaction.act_one _ _
    · exact IsAlgebraCoaction.act_one _ _
  · have h₁ : f.comp h'.toAlgHom = f.comp h := by
      rw [hh, ← hh', ← hc, ← AlgHom.comp_assoc]
      exact U₀.isAlgebraCoaction.act_comp_of_isEquivariant U.isAlgebraCoaction h'.isEquivariant
        (i.comp r.toAlgHom) c
    exact Hom.ext (AlgHom.ext fun a => hf (DFunLike.congr_fun h₁ a))

end HopfAlgebra.AffineTorsor

end
