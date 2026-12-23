import Canon.Lemmas.DerivedGeometry.EtaleLift.ObstructionLifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms

/-!
# Maps out of a cell extension and their effect on `H₀`

Let `E` be a cell extension of `B`.  If the derivation tests of degree at least two are null, every
map on `H₀` compatible with a map `g : B ⟶ S` comes from a map `E ⟶ S` that extends `g`.  If those
of degree one are null as well, two such maps with the same effect on `H₀` are homotopic relative
to `B`.

## Main results

* `DerivedGeometry.CellExtension.exists_lift_zeroHomology`: existence.
* `DerivedGeometry.CellExtension.exists_homotopy_extending`,
  `DerivedGeometry.CellExtension.exists_homotopy_of_zeroHomology_eq`: uniqueness up to homotopy.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum

namespace CommDGAlgCat

variable (k : Type u) [CommRing k]

/-- The zero algebra. -/
noncomputable def zeroAlgebra : CommDGAlgCat.{u} k :=
  letI : Algebra k PUnit.{u + 1} :=
    { algebraMap :=
        { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => rfl
      smul := fun _ _ => PUnit.unit
      smul_def' := fun _ _ => rfl }
  DerivedGeometry.linearTarget k PUnit.{u + 1} (fun i : PEmpty.{u + 1} => i.elim)

instance : Subsingleton (zeroAlgebra k).obj.carrier :=
  ⟨fun _ _ => TrivSqZeroExt.ext (M := PEmpty.{u + 1} →₀ PUnit.{u + 1}) rfl
    (Finsupp.ext fun i => i.elim)⟩

variable {k}

/-- The map to the zero algebra. -/
noncomputable def toZeroAlgebra (S : CommDGAlgCat.{u} k) : S ⟶ zeroAlgebra k :=
  ObjectProperty.homMk
    { toAlgHom :=
        { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
          map_mul' := fun _ _ => Subsingleton.elim _ _, map_zero' := rfl,
          map_add' := fun _ _ => Subsingleton.elim _ _,
          commutes' := fun _ => Subsingleton.elim _ _ }
      map_mem := fun _ => zero_mem _
      map_d := fun _ => Subsingleton.elim _ _ }

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {E : CellExtension B}
  {S : CommDGAlgCat.{u} k} (GA : FreeGenerators E.total) (GS : FreeGenerators S)

attribute [local instance] CellExtension.order

/-- An algebra map out of an extension induces a given map on the classes of degree zero as soon
as it does on the base and on the cells of degree zero. -/
theorem classZero_eq_of_generators (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    {g : B ⟶ S} (ψ : E.total.zeroHomology →ₐ[k] S.zeroHomology)
    (hψ : ψ.comp (mapZeroHomology E.incl) = mapZeroHomology g)
    (G : E.total.obj.carrier →ₐ[k] S.obj.carrier)
    (hGB : ∀ a, G (E.incl.hom.toAlgHom a) = g.hom.toAlgHom a)
    (hGmem : ∀ i, G (E.gen i) ∈ S.obj.deg (E.degree i : ℤ))
    (hG : ∀ i, E.degree i = 0 → GS.classZero (G (E.gen i)) = ψ (GA.classZero (E.gen i)))
    (r : E.total.obj.carrier) : GS.classZero (G r) = ψ (GA.classZero r) := by
  refine AlgHom.congr_fun (algHom_ext (φ := GS.classZero.comp G) (ψ := ψ.comp GA.classZero)
    (fun a => ?_) fun i => ?_) r
  · show GS.classZero (G (E.incl.hom.toAlgHom a)) = ψ (GA.classZero (E.incl.hom.toAlgHom a))
    rw [hGB]
    induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, ha, ha']
    | @homogeneous m a =>
      rcases eq_or_ne m 0 with rfl | hm
      · let z : B.zeroCycles := ⟨a.1, a.2, hB _ (by omega) _ (B.obj.d_mem a.2)⟩
        have h₁ : GS.classZero (g.hom.toAlgHom a.1) =
            mapZeroHomology g (B.toZeroHomology z) :=
          congrArg S.toZeroHomology (Subtype.ext (decompose_of_mem_same _ (g.hom.map_mem a.2)))
        have h₂ : GA.classZero (E.incl.hom.toAlgHom a.1) =
            mapZeroHomology E.incl (B.toZeroHomology z) :=
          congrArg E.total.toZeroHomology
            (Subtype.ext (decompose_of_mem_same _ (E.incl.hom.map_mem a.2)))
        rw [h₁, h₂, ← hψ]
        rfl
      · rw [GS.classZero_of_ne hm (g.hom.map_mem a.2),
          GA.classZero_of_ne hm (E.incl.hom.map_mem a.2), map_zero]
  · show GS.classZero (G (E.gen i)) = ψ (GA.classZero (E.gen i))
    by_cases hi : E.degree i = 0
    · exact hG i hi
    · rw [GS.classZero_of_ne (by omega : (E.degree i : ℤ) ≠ 0) (hGmem i),
        GA.classZero_of_ne (by omega : (E.degree i : ℤ) ≠ 0) (E.gen_mem i), map_zero]

include GS in
/-- If the tests of degree at least two are null, every compatible map on `H₀` lifts. -/
theorem exists_lift_zeroHomology (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) (g : B ⟶ S)
    (ψ : E.total.zeroHomology →ₐ[k] S.zeroHomology)
    (hψ : ψ.comp (mapZeroHomology E.incl) = mapZeroHomology g)
    (hT : ∀ j : ℕ, 2 ≤ j → NullTests E.incl GA.classZero j) :
    ∃ F : E.total ⟶ S, E.incl ≫ F = g ∧ mapZeroHomology F = ψ := by
  classical
  choose a ha hac using fun i => GS.exists_classZero_eq (ψ (GA.classZero (E.gen i)))
  let y₀ : E.Index → S.obj.carrier := fun i => if E.degree i = 0 then a i else 0
  have hy₀ : ∀ i, y₀ i ∈ S.obj.deg (E.degree i : ℤ) := fun i => by
    by_cases hi : E.degree i = 0
    · rw [show y₀ i = a i from if_pos hi, hi]
      exact ha i
    · rw [show y₀ i = 0 from if_neg hi]
      exact zero_mem _
  have hclass : ∀ r, GS.classZero (extend g hy₀ r) = ψ (GA.classZero r) :=
    classZero_eq_of_generators GA GS hB ψ hψ (extend g hy₀) (fun x => extend_coeff g hy₀ x)
      (fun i => extend_mem_deg g hy₀ (E.gen_mem i)) fun i hi => by
        exact (congrArg GS.classZero ((extend_gen g hy₀ i).trans (if_pos hi))).trans (hac i)
  have hbd : ∀ i, E.degree i = 1 → extend g hy₀ (E.val i) ∈ boundaryZero S := fun i hi => by
    have hval : extend g hy₀ (E.val i) ∈ S.obj.deg 0 := by
      have := extend_mem_deg g hy₀ (E.val_mem i)
      rwa [show ((E.degree i : ℤ) - 1) = 0 by omega] at this
    refine (GS.classZero_eq_zero_iff hval).1 ?_
    have h := hclass (E.total.obj.d (E.gen i))
    rw [GA.classZero_d, map_zero, E.d_gen] at h
    exact h
  choose c hc hdc using hbd
  let y₁ : E.Index → S.obj.carrier := fun i => if hi : E.degree i = 1 then c i hi else y₀ i
  have hy₁ : ∀ i, y₁ i ∈ S.obj.deg (E.degree i : ℤ) := fun i => by
    by_cases hi : E.degree i = 1
    · rw [show y₁ i = c i hi from dif_pos hi, hi]
      exact hc i hi
    · rw [show y₁ i = y₀ i from dif_neg hi]
      exact hy₀ i
  have hy : IsPartialLift g (toZeroAlgebra S) (toZeroAlgebra E.total) 2 y₁ := by
    refine ⟨hy₁, fun i => Subsingleton.elim _ _, fun i hi => ?_⟩
    rcases Nat.lt_or_ge (E.degree i) 1 with hi0 | hi1
    · rw [show y₁ i = y₀ i from dif_neg (by omega), show y₀ i = a i from if_pos (by omega),
        GS.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (S.obj.d_mem (ha i))]
      have hv := extend_mem_deg g hy₁ (E.val_mem i)
      exact (GS.eq_zero_of_neg (by omega : (E.degree i : ℤ) - 1 < 0) hv).symm
    · have hi' : E.degree i = 1 := by omega
      rw [show y₁ i = c i hi' from dif_pos hi', hdc]
      exact extend_congr E g hy₀ hB hy₁ (fun l hl => (show y₁ l = y₀ l from dif_neg (show ¬ E.degree l = 1 by omega)).symm) (E.val_mem i)
  obtain ⟨F, hFg, -, hF₀⟩ := hy.exists_lift GA hB
    (f := toZeroAlgebra E.total) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun _ => Subsingleton.elim _ _)))
    (fun h => absurd h one_ne_zero) fun m hm => hT (m + 1) (by omega)
  have hF : ∀ r, GS.classZero (F.hom.toAlgHom r) = ψ (GA.classZero r) :=
    classZero_eq_of_generators GA GS hB ψ hψ F.hom.toAlgHom
      (fun x => congrArg (fun G : B ⟶ S => G.hom.toAlgHom x) hFg)
      (fun i => F.hom.map_mem (E.gen_mem i)) fun i hi => by
        have hb := hF₀ i hi
        rw [show y₁ i = y₀ i from dif_neg (by omega), show y₀ i = a i from if_pos hi] at hb
        have hmem : F.hom.toAlgHom (E.gen i) - a i ∈ S.obj.deg 0 := boundaryZero_le_deg hb
        rw [← hac i, ← sub_eq_zero, ← map_sub]
        exact (GS.classZero_eq_zero_iff hmem).2 hb
  refine ⟨F, hFg, AlgHom.ext fun x => ?_⟩
  obtain ⟨r, -, rfl⟩ := GA.exists_classZero_eq x
  rw [← hF r, classZero_map GS GA]

include GS in
/-- If the tests of positive degree are null, two maps with the same effect on `H₀` are joined
by a homotopy that extends a given one between their restrictions to the base. -/
theorem exists_homotopy_extending (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (F₀ F₁ : E.total ⟶ S) (g : B ⟶ PathForms.obj S) (hg₀ : g ≫ PathForms.eval S 0 = E.incl ≫ F₀)
    (hg₁ : g ≫ PathForms.eval S 1 = E.incl ≫ F₁)
    (h₀ : mapZeroHomology F₀ = mapZeroHomology F₁)
    (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) :
    ∃ H : E.total ⟶ PathForms.obj S, E.incl ≫ H = g ∧
      H ≫ PathForms.eval S 0 = F₀ ∧ H ≫ PathForms.eval S 1 = F₁ := by
  classical
  let z := toZeroAlgebra S
  have hz : PathForms.eval S 0 ≫ z = PathForms.eval S 1 ≫ z :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => Subsingleton.elim _ _))
  have hFz : F₀ ≫ z = F₁ ≫ z :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => Subsingleton.elim _ _))
  let p : PathForms.obj S ⟶ fibreProduct z z :=
    fibreLift (PathForms.eval S 0) (PathForms.eval S 1) hz
  let f : E.total ⟶ fibreProduct z z := fibreLift F₀ F₁ hFz
  have hp0 : ∀ x, (fibreFst z z).hom.toAlgHom (p.hom.toAlgHom x) =
      (PathForms.eval S 0).hom.toAlgHom x := fun _ => rfl
  have hp1 : ∀ x, (fibreSnd z z).hom.toAlgHom (p.hom.toAlgHom x) =
      (PathForms.eval S 1).hom.toAlgHom x := fun _ => rfl
  have hpf : g ≫ p = E.incl ≫ f := by
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => fibre_ext ?_ ?_))
    · exact congrArg (fun G : B ⟶ S => G.hom.toAlgHom x) hg₀
    · exact congrArg (fun G : B ⟶ S => G.hom.toAlgHom x) hg₁
  -- The cycles of degree zero that vanish at both ends bound.
  have hK : kernelCycles p 0 ≤ boundaryZero (PathForms.obj S) := fun x hx => by
    obtain ⟨hx, hdx, hpx⟩ := mem_kernelCycles.1 hx
    obtain ⟨w, hw, -, -, hwx⟩ := PathForms.exists_primitive_of_start z hx
      (by
        induction (PathForms.map z).hom.toAlgHom x
          using (PathForms.ofTensor (zeroAlgebra k)).surjective.forall.2 with
        | _ u =>
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => rw [map_add, hu, hv, add_zero]
          | tmul u v => rw [Subsingleton.elim u 0, TensorProduct.zero_tmul, map_zero])
      ((hp0 x).symm.trans (by rw [hpx, map_zero])) hdx
    exact ⟨w, by simpa using hw, hwx⟩
  -- Start values: straight paths, by a primitive in degree zero.
  have hprim : ∀ i, E.degree i = 0 → ∃ e ∈ S.obj.deg 1,
      S.obj.d e = F₁.hom.toAlgHom (E.gen i) - F₀.hom.toAlgHom (E.gen i) := fun i hi => by
    have hmem : ∀ F : E.total ⟶ S, F.hom.toAlgHom (E.gen i) ∈ S.obj.deg 0 := fun F => by
      simpa [hi] using F.hom.map_mem (E.gen_mem i)
    refine (GS.classZero_eq_zero_iff (sub_mem (hmem F₁) (hmem F₀))).1 ?_
    rw [map_sub, classZero_map GS GA, classZero_map GS GA, h₀, sub_self]
  choose e he hde using hprim
  let y : E.Index → (PathForms.obj S).obj.carrier := fun i =>
    (PathForms.const S).hom.toAlgHom (F₀.hom.toAlgHom (E.gen i)) +
      if hi : E.degree i = 0 then
        (PathForms.obj S).obj.d ((PathForms.const S).hom.toAlgHom (e i hi) * PathForms.coord S)
      else (PathForms.const S).hom.toAlgHom
        (F₁.hom.toAlgHom (E.gen i) - F₀.hom.toAlgHom (E.gen i)) * PathForms.coord S
  have hcoord : ∀ {m : ℤ} {a : S.obj.carrier}, a ∈ S.obj.deg m →
      (PathForms.const S).hom.toAlgHom a * PathForms.coord S ∈ (PathForms.obj S).obj.deg m :=
    fun ha => by
      simpa using SetLike.mul_mem_graded ((PathForms.const S).hom.map_mem ha) PathForms.coord_mem
  have hy : IsPartialLift g p f 1 y := by
    have hmem : ∀ i, y i ∈ (PathForms.obj S).obj.deg (E.degree i : ℤ) := fun i => by
      refine add_mem ((PathForms.const S).hom.map_mem (F₀.hom.map_mem (E.gen_mem i))) ?_
      split_ifs with hi
      · rw [hi]
        simpa using (PathForms.obj S).obj.d_mem (hcoord (he i hi))
      · exact hcoord (sub_mem (F₁.hom.map_mem (E.gen_mem i)) (F₀.hom.map_mem (E.gen_mem i)))
    refine ⟨hmem, fun i => fibre_ext ?_ ?_, fun i hi => ?_⟩
    · rw [hp0]
      show (PathForms.eval S 0).hom.toAlgHom (_ + _) = F₀.hom.toAlgHom (E.gen i)
      rw [map_add, PathForms.eval_const]
      split_ifs
      · rw [(PathForms.eval S 0).hom.map_d, map_mul, PathForms.eval_coord, if_neg (by decide),
          mul_zero, map_zero, add_zero]
      · rw [map_mul, PathForms.eval_coord, if_neg (by decide), mul_zero, add_zero]
    · rw [hp1]
      show (PathForms.eval S 1).hom.toAlgHom (_ + _) = F₁.hom.toAlgHom (E.gen i)
      rw [map_add, PathForms.eval_const]
      split_ifs with hi
      · rw [(PathForms.eval S 1).hom.map_d, map_mul, PathForms.eval_coord, if_pos rfl, mul_one,
          PathForms.eval_const, hde, add_sub_cancel]
      · rw [map_mul, PathForms.eval_coord, if_pos rfl, mul_one, PathForms.eval_const,
          add_sub_cancel]
    · have hi0 : E.degree i = 0 := by omega
      have hv : E.val i = 0 :=
        E.eq_zero_of_neg hB _ (by omega : (E.degree i : ℤ) - 1 < 0) _ (E.val_mem i)
      rw [hv, map_zero]
      show (PathForms.obj S).obj.d (_ + _) = 0
      rw [map_add, dif_pos hi0, (PathForms.obj S).obj.d_d, add_zero,
        ← (PathForms.const S).hom.map_d, GS.eq_zero_of_neg (by omega : (E.degree i : ℤ) - 1 < 0)
          (S.obj.d_mem (F₀.hom.map_mem (E.gen_mem i))), map_zero]
  obtain ⟨H, hHg, hHp, -⟩ := hy.exists_lift GA hB hpf (fun _ => hK) fun m _ =>
    hT (m + 1) (Nat.le_add_left 1 m)
  refine ⟨H, hHg, ?_, ?_⟩
  · exact (congrArg (fun G : E.total ⟶ fibreProduct z z => G ≫ fibreFst z z) hHp :)
  · exact (congrArg (fun G : E.total ⟶ fibreProduct z z => G ≫ fibreSnd z z) hHp :)

include GS in
/-- If the tests of positive degree are null, two maps that agree on the base and on `H₀` are
homotopic relative to the base. -/
theorem exists_homotopy_of_zeroHomology_eq (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (F₀ F₁ : E.total ⟶ S) (hF : E.incl ≫ F₀ = E.incl ≫ F₁)
    (h₀ : mapZeroHomology F₀ = mapZeroHomology F₁)
    (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) :
    ∃ H : E.total ⟶ PathForms.obj S, E.incl ≫ H = E.incl ≫ F₀ ≫ PathForms.const S ∧
      H ≫ PathForms.eval S 0 = F₀ ∧ H ≫ PathForms.eval S 1 = F₁ := by
  have hev : ∀ v, (E.incl ≫ F₀ ≫ PathForms.const S) ≫ PathForms.eval S v = E.incl ≫ F₀ := fun v =>
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => PathForms.eval_const v _))
  exact exists_homotopy_extending GA GS hB F₀ F₁ _ (hev 0) ((hev 1).trans hF) h₀ hT

end DerivedGeometry.CellExtension
