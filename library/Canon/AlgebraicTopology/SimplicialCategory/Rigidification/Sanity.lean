import Canon.AlgebraicTopology.SimplicialCategory.Rigidification
import Canon.Lemmas.SimplicialCategory.FreeRigidification
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Canon.Models.SimplicialThickeningHoms

section

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet

theorem simplicialThickening_path_succ_subsingleton {n : ℕ} (i : Fin n) :
    Subsingleton (SimplicialThickening.Path i.castSucc i.succ) := by
  have key : ∀ (r : SimplicialThickening.Path i.castSucc i.succ) (k : Fin (n + 1)),
      k ∈ r.I ↔ k = i.castSucc ∨ k = i.succ := by
    intro r k
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have h1 : (i : ℕ) ≤ k := r.left_le k hk
      have h2 : (k : ℕ) ≤ i + 1 := r.le_right k hk
      rcases Nat.lt_or_ge (k : ℕ) (i + 1) with h | h
      · left; ext; simp only [Fin.val_castSucc]; omega
      · right; ext; simp only [Fin.val_succ]; omega
    · rintro (rfl | rfl)
      exacts [r.left, r.right]
  exact ⟨fun p q ↦ SimplicialThickening.Path.ext (Set.ext fun k ↦ by rw [key p, key q])⟩

theorem simplicialThickening_path_isEmpty {n : ℕ} {i j : Fin n} (h : i < j) :
    IsEmpty (SimplicialThickening.Path j i) :=
  ⟨fun p ↦ absurd p.le (not_le.mpr h)⟩

theorem rigidification_stdSimplex (n : ℕ) :
    ∃ R : Rigidification (Δ[n] : SSet.{u}),
      R.carrier = SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
  ⟨stdSimplexRigidification n, rfl⟩

theorem Rigidification.desc_unit {X : SSet.{u}} (R : Rigidification X) :
    R.desc R.unit = EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun _ _ ↦ rfl).symm

theorem Rigidification.map_id {X : SSet.{u}} (R : Rigidification X) :
    Rigidification.map (𝟙 X) R R = EnrichedFunctor.id SSet.{u} R.carrier := by
  rw [Rigidification.map, Category.id_comp, R.desc_unit]

theorem Rigidification.isEmpty_carrier (R : Rigidification (⊥_ SSet.{u})) : IsEmpty R.carrier :=
  ⟨fun c ↦ ((R.desc (E := SimplicialThickening (ULift.{u} (Fin 0))) (initial.to _)).obj
    c).as.down.elim0⟩

theorem Rigidification.desc_comp_desc {X : SSet.{u}} (R S : Rigidification X) :
    (R.desc S.unit).comp SSet.{u} (S.desc R.unit) = EnrichedFunctor.id SSet.{u} R.carrier := by
  rw [← R.desc_unit]
  refine R.uniq R.unit _ fun n σ ↦ ?_
  change EnrichedFunctor.comp SSet ((R.unit.app n σ).comp SSet (R.desc S.unit))
    (S.desc R.unit) = _
  rw [R.fac, S.fac]

theorem Rigidification.desc_obj {X : SSet.{u}} (R S : Rigidification X) (x : X _⦋0⦌) :
    (R.desc S.unit).obj (R.obj x) = S.obj x :=
  congrArg (fun F ↦ EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up 0)))
    (R.fac S.unit (op ⦋0⦌) x)

theorem Rigidification.obj_bijective_of {X : SSet.{u}} (R S : Rigidification X)
    (h : Function.Bijective S.obj) : Function.Bijective R.obj := by
  have hl : ∀ a, (S.desc R.unit).obj ((R.desc S.unit).obj a) = a := fun a ↦
    congrArg (fun F ↦ EnrichedFunctor.obj F a) (R.desc_comp_desc S)
  have hr : ∀ b, (R.desc S.unit).obj ((S.desc R.unit).obj b) = b := fun b ↦
    congrArg (fun F ↦ EnrichedFunctor.obj F b) (S.desc_comp_desc R)
  have hR : R.obj = (S.desc R.unit).obj ∘ S.obj := funext fun x ↦ by
    rw [Function.comp_apply, ← R.desc_obj S x, hl]
  rw [hR]
  exact (Function.bijective_iff_has_inverse.mpr ⟨_, hr, hl⟩).comp h

theorem stdSimplexRigidification_obj (n : ℕ) (x : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (stdSimplexRigidification.{u} n).obj x = ⟨⟨stdSimplex.obj₀Equiv x⟩⟩ :=
  rfl

theorem Rigidification.obj_bijective_stdSimplex (n : ℕ) (R : Rigidification (Δ[n] : SSet.{u})) :
    Function.Bijective R.obj := by
  refine R.obj_bijective_of (stdSimplexRigidification n) ⟨fun a b h ↦ ?_, fun ⟨⟨k⟩⟩ ↦ ?_⟩
  · rw [stdSimplexRigidification_obj, stdSimplexRigidification_obj] at h
    exact stdSimplex.obj₀Equiv.injective (congrArg (fun t ↦ t.as.down) h)
  · exact ⟨stdSimplex.obj₀Equiv.symm k, by
      rw [stdSimplexRigidification_obj, Equiv.apply_symm_apply]⟩

abbrev Necklace.simplex (N : ℕ) : Necklace :=
  ⟨N, {0, Fin.last N}, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem Necklace.simplex_toSubcomplex (N : ℕ) : (Necklace.simplex N).toSubcomplex.{u} = ⊤ := by
  refine eq_top_iff.mpr fun U σ _ c hc p q h ↦ ?_
  change c ∈ ({0, Fin.last N} : Finset (Fin (N + 1))) at hc
  rw [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact Fin.not_lt_zero _ h.1
  · exact not_lt.mpr (Fin.le_last _) h.2

theorem Necklace.wedge_not_mem :
    stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∉
      (⟨2, Finset.univ, Finset.mem_univ _, Finset.mem_univ _⟩ : Necklace).toSubcomplex.{u}.obj
        (op ⦋2⦌) :=
  fun h ↦ h 1 (Finset.mem_univ _) 0 2 ⟨by decide, by decide⟩

noncomputable def vertexNecklace {X : SSet.{u}} (x : X _⦋0⦌) :
    NecklaceIn X
      ((SSet.const x : ((Necklace.simplex 0).toSubcomplex.{u} : SSet.{u}) ⟶ X).app _
        ((Necklace.simplex 0).vertex 0))
      ((SSet.const x : ((Necklace.simplex 0).toSubcomplex.{u} : SSet.{u}) ⟶ X).app _
        ((Necklace.simplex 0).vertex (Fin.last _))) where
  toNecklace := Necklace.simplex 0
  map := SSet.const x
  map_first := rfl
  map_last := rfl

theorem vertexNecklace_isTotallyNonDegenerate {X : SSet.{u}} (x : X _⦋0⦌) :
    (vertexNecklace x).IsTotallyNonDegenerate :=
  fun a _ b _ hab ↦ absurd (hab : (a : ℕ) < b) (by have : (b : ℕ) < 1 := b.isLt; omega)

noncomputable def edgeNecklaceIn {X : SSet.{u}} (e : X _⦋1⦌) :
    NecklaceIn X ((yonedaEquiv.symm e).app _ (stdSimplex.const 1 0 _))
      ((yonedaEquiv.symm e).app _ (stdSimplex.const 1 (Fin.last 1) _)) where
  toNecklace := Necklace.simplex 1
  map := Subcomplex.ι _ ≫ yonedaEquiv.symm e
  map_first := rfl
  map_last := rfl

theorem edgeNecklace_isTotallyNonDegenerate_iff {X : SSet.{u}} (e : X _⦋1⦌) :
    (edgeNecklaceIn e).IsTotallyNonDegenerate ↔ e ∈ X.nonDegenerate 1 := by
  have hσ : stdSimplex.objEquiv (m := op ⦋1⦌) (n := ⦋1⦌)
      ((Necklace.simplex 1).beadSimplex.{u} 0 (Fin.last _)) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (by
      have := i.isLt; change (i : ℕ) < 2 at this; change min (0 + (i : ℕ)) 1 = i; omega)))
  have key : ∀ h, (edgeNecklaceIn e).map.app _
      ⟨(Necklace.simplex 1).beadSimplex 0 (Fin.last _), h⟩ ∈ X.nonDegenerate 1 ↔
        e ∈ X.nonDegenerate 1 := by
    intro h
    show X.map (stdSimplex.objEquiv (m := op ⦋1⦌) (n := ⦋1⦌)
      ((Necklace.simplex 1).beadSimplex 0 (Fin.last _))).op e ∈ X.nonDegenerate 1 ↔ _
    rw [hσ, op_id, CategoryTheory.Functor.map_id_apply]
  have hmem : (Necklace.simplex 1).beadSimplex.{u} 0 (Fin.last _) ∈
      (Necklace.simplex 1).toSubcomplex.obj _ := by
    rw [Necklace.simplex_toSubcomplex]; exact Set.mem_univ _
  refine ⟨fun h ↦ (key hmem).mp (h 0 (Finset.mem_insert_self _ _) (Fin.last _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) Nat.one_pos (fun c _ hc ↦ ?_) hmem),
    fun he a _ b _ hab _ hσ' ↦ ?_⟩
  · have h1 : 0 < (c : ℕ) := hc.1
    have h2 : (c : ℕ) < 1 := hc.2
    omega
  · have h1 : (a : ℕ) < b := hab
    have h2 : (b : ℕ) < 2 := b.isLt
    obtain rfl : a = 0 := Fin.ext (by change (a : ℕ) = 0; omega)
    obtain rfl : b = Fin.last _ := Fin.ext (by change (b : ℕ) = 1; omega)
    exact (key hσ').mpr he

theorem edgeNecklace_degenerate_not {X : SSet.{u}} (x : X _⦋0⦌) :
    ¬ (edgeNecklaceIn (X.σ 0 x)).IsTotallyNonDegenerate := by
  rw [edgeNecklace_isTotallyNonDegenerate_iff]
  exact fun h ↦ h (X.σ_mem_degenerate 0 x)

theorem Necklace.split_le (T : Necklace) (S : Finset (Fin (T.N + 1))) (h : T.joins ⊆ S) :
    (T.split S h).toSubcomplex.{u} ≤ T.toSubcomplex :=
  fun _ _ hσ c hc ↦ hσ c (h hc)

theorem Necklace.split_univ_not_mem :
    stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∉ ((Necklace.simplex 2).split Finset.univ
      (Finset.subset_univ _)).toSubcomplex.{u}.obj (op ⦋2⦌) :=
  fun h ↦ h 1 (Finset.mem_univ _) 0 2 ⟨by decide, by decide⟩

noncomputable def simplexFlag : FlaggedNecklace (Δ[2] : SSet.{u})
    ((Necklace.simplex 2).toSubcomplex.ι.app _ ((Necklace.simplex 2).vertex 0))
    ((Necklace.simplex 2).toSubcomplex.ι.app _ ((Necklace.simplex 2).vertex (Fin.last _))) 1 where
  toNecklace := Necklace.simplex 2
  map := Subcomplex.ι _
  map_first := rfl
  map_last := rfl
  flag := ![{0, Fin.last 2}, Finset.univ]
  flag_mono i j hij := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, Finset.subset_univ _, absurd hij (by decide), le_rfl]
  joins_eq := rfl
  flag_last := rfl

theorem simplexFlag_faceZero_not_mem :
    stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∉
      simplexFlag.{u}.faceZero.toNecklace.toSubcomplex.obj (op ⦋2⦌) :=
  fun h ↦ h 1 (Finset.mem_univ _) 0 2 ⟨by decide, by decide⟩

theorem FlaggedNecklace.innerFace_degeneracy {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (F : FlaggedNecklace X x y n) (i : Fin (n + 1)) (h₀ : i.castSucc ≠ 0)
    (hl : i.castSucc ≠ Fin.last _) :
    ((F.degeneracy i).innerFace i.castSucc h₀ hl).toNecklaceIn = F.toNecklaceIn ∧
      ((F.degeneracy i).innerFace i.castSucc h₀ hl).flag = F.flag :=
  ⟨rfl, funext fun k ↦ congrArg F.flag (Fin.predAbove_succAbove i k)⟩

theorem simplexFlag_lastFace :
    simplexFlag.{u}.lastFace.toNecklace.N = 1 ∧
      simplexFlag.{u}.lastFace.toNecklace.joins = Finset.univ := by
  refine ⟨rfl, Finset.eq_univ_of_forall fun k ↦ ?_⟩
  show k ∈ Finset.preimage {0, Fin.last 2}
    (simplexFlag.{u}.toNecklace.restrictEmb (simplexFlag.{u}.flag (Fin.last 0).castSucc) _)
    (Necklace.restrictEmb _ (simplexFlag.{u}.flag (Fin.last 0).castSucc) _).injective.injOn
  exact Finset.mem_preimage.mpr (Finset.orderEmbOfFin_mem _ _ k)

theorem rightHomCell_zero_isIso_inl : IsIso (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0) := by
  have h0 : ∀ a : Fin 2, a ∈ Finset.univ.erase (Fin.last (0 + 1)) → a = 0 := by decide
  have : IsIso (SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (stdSimplex.face.{u} (Finset.univ.erase (Fin.last (0 + 1))) : SSet.{u}) ⟶ Δ[0]) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨d⟩⟩
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ ↦ Subtype.ext (stdSimplex.ext _ _ fun i ↦ ?_), fun t ↦
      ⟨⟨stdSimplex.const 1 0 _, (stdSimplex.mem_face_iff _ _).2 fun i ↦
        Finset.mem_erase.2 ⟨(show (0 : Fin 2) ≠ 1 by decide), Finset.mem_univ _⟩⟩,
      stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _⟩⟩
    rw [h0 _ ((stdSimplex.mem_face_iff _ _).1 a.2 i), h0 _ ((stdSimplex.mem_face_iff _ _).1 b.2 i)]
  infer_instance

theorem rightHomCell_zero : Nonempty (rightHomCell.{u} 0 ≅ Δ[1]) :=
  have := rightHomCell_zero_isIso_inl.{u}
  ⟨(asIso (pushout.inl _ _)).symm⟩

theorem nonempty_iso_stdSimplex_zero (Y : SSet.{u}) (h : ∀ n, Subsingleton (Y.obj n))
    (h' : ∀ n, Nonempty (Y.obj n)) : Nonempty (Y ≅ Δ[0]) := by
  have hΔ : ∀ n, Subsingleton ((Δ[0] : SSet.{u}).obj n) := fun ⟨⟨d⟩⟩ ↦
    ⟨fun a b ↦ stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  exact ⟨NatIso.ofComponents (fun n ↦ have := h n; have := hΔ n
    Equiv.toIso (equivOfSubsingletonOfSubsingleton (fun _ ↦ stdSimplex.const 0 0 n)
      (fun _ ↦ Classical.choice (h' n))))
    (fun {_ m} _ ↦ by have := hΔ m; ext; exact Subsingleton.elim _ _)⟩

theorem simplicialThickening_sHom_zero_one (p q : SimplicialThickening (ULift.{u} (Fin 2)))
    (hp : p.as.down = 0) (hq : q.as.down = 1) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom p q : SSet.{u}).obj n) ∧ Nonempty ((sHom p q : SSet.{u}).obj n) := by
  obtain ⟨⟨p⟩⟩ := p
  obtain ⟨⟨q⟩⟩ := q
  dsimp only at hp hq
  subst hp hq
  have key : ∀ f : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩, ∀ t, t ∈ f.I :=
    fun f ⟨t⟩ ↦ by
      fin_cases t
      exacts [f.left, f.right]
  have : Subsingleton (SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩) :=
    ⟨fun f g ↦ SimplicialThickening.Path.ext (Set.ext fun t ↦ iff_of_true (key f t) (key g t))⟩
  refine ⟨⟨fun F G ↦ CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
      fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩,
    ⟨(Functor.const _).obj
      { I := Set.univ
        left := Set.mem_univ _
        right := Set.mem_univ _
        left_le := fun k _ ↦ Fin.zero_le k.down
        le_right := fun k _ ↦ Fin.le_last k.down }⟩⟩

theorem enrichedFunctor_map_comp_eqToHom {C : Type u} [EnrichedCategory SSet.{u} C]
    (H : EnrichedFunctor SSet.{u} C C) (h : H = EnrichedFunctor.id SSet.{u} C) (a b : C) :
    H.map a b ≫ eqToHom (by subst h; rfl) = 𝟙 _ := by
  subst h
  exact Category.comp_id _

theorem retract_subsingleton_nonempty {A B : SSet.{u}} (φ : A ⟶ B) (ρ : B ⟶ A) (h : φ ≫ ρ = 𝟙 A)
    (n : SimplexCategoryᵒᵖ) (hB : Subsingleton (B.obj n) ∧ Nonempty (B.obj n)) :
    Subsingleton (A.obj n) ∧ Nonempty (A.obj n) := by
  have hρ : ∀ a, ρ.app n (φ.app n a) = a := fun a ↦ congrArg (fun f ↦ f.app n a) h
  obtain ⟨h1, ⟨b⟩⟩ := hB
  exact ⟨⟨fun a a' ↦ (hρ a).symm.trans
    ((congrArg (fun z ↦ ρ.app n z) (Subsingleton.elim _ _)).trans (hρ a'))⟩, ⟨ρ.app n b⟩⟩

theorem straighteningQ_zero (R : Rigidification (rightHomCell.{u} 0)) :
    Nonempty (straighteningQ 0 R ≅ Δ[0]) := by
  have := rightHomCell_zero_isIso_inl.{u}
  let S := Rigidification.ofIso (asIso (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).symm
    (stdSimplexRigidification.{u} 1)
  have hinl : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      (inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app _
        ((pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0).app _ v) = v := fun v ↦
    congrArg (fun f : Δ[1] ⟶ Δ[1] ↦ f.app (op ⦋0⦌) v) (IsIso.hom_inv_id _)
  have hsrc : ((R.desc S.unit).obj (R.obj (rightHomCell.source 0))).as.down = 0 := by
    rw [R.desc_obj S]
    have hc := pushout.condition
      (f := (stdSimplex.face.{u} (Finset.univ.erase (Fin.last (0 + 1)))).ι)
      (g := SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))
    have hv := congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨_, (stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2
      (Finset.mem_erase.2 ⟨(show (0 : Fin 2) ≠ 1 by decide), Finset.mem_univ _⟩)⟩) hc
    show stdSimplex.obj₀Equiv ((inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app _
      (rightHomCell.source 0)) = 0
    exact (congrArg (fun t ↦ stdSimplex.obj₀Equiv
      ((inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app (op ⦋0⦌) t)) hv.symm).trans
      ((congrArg stdSimplex.obj₀Equiv (hinl _)).trans (Equiv.apply_symm_apply _ _))
  have htgt : ((R.desc S.unit).obj (R.obj (rightHomCell.target 0))).as.down = 1 := by
    rw [R.desc_obj S]
    show stdSimplex.obj₀Equiv ((inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app _
      (rightHomCell.target 0)) = 1
    rw [rightHomCell.target]
    exact (congrArg stdSimplex.obj₀Equiv (hinl _)).trans (Equiv.apply_symm_apply _ _)
  have hret := enrichedFunctor_map_comp_eqToHom _ (R.desc_comp_desc S)
    (R.obj (rightHomCell.source 0)) (R.obj (rightHomCell.target 0))
  have hφρ := (Category.assoc _ _ _).symm.trans hret
  exact nonempty_iso_stdSimplex_zero _
    (fun n ↦ (retract_subsingleton_nonempty _ _ hφρ n
      (simplicialThickening_sHom_zero_one _ _ hsrc htgt n)).1)
    (fun n ↦ (retract_subsingleton_nonempty _ _ hφρ n
      (simplicialThickening_sHom_zero_one _ _ hsrc htgt n)).2)

theorem rightHomCell_one_vertex :
    (pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _ (stdSimplex.obj₀Equiv.symm 0) =
        (pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _ (stdSimplex.obj₀Equiv.symm 1) ∧
      (pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _ (stdSimplex.obj₀Equiv.symm 0) ≠
        (pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _ (stdSimplex.obj₀Equiv.symm 2) := by
  have key : ∀ i : Fin 3, i ≠ 2 → (pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _
      (stdSimplex.obj₀Equiv.symm i) = rightHomCell.source 1 := fun i hi ↦ by
    have hc := pushout.condition (f := (stdSimplex.face.{u} (Finset.univ.erase (Fin.last 2))).ι)
      (g := SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))
    exact congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨_, (stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)⟩) hc
  refine ⟨(key 0 (by decide)).trans (key 1 (by decide)).symm, fun h ↦ ?_⟩
  have hw : (stdSimplex.face.{u} (Finset.univ.erase (Fin.last 2))).ι ≫
      stdSimplex.map (SimplexCategory.σ 0) = SSet.const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[0] : SSet.{u}) _⦋0⦌) ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    ext ⟨⟨d⟩⟩ : 3
    funext w
    refine stdSimplex.ext _ _ fun i ↦ ?_
    have hi := (stdSimplex.mem_face_iff _ _).1 w.2 i
    change (SimplexCategory.σ (0 : Fin 2)).toOrderHom (w.1 i) = 0
    revert hi
    generalize w.1 i = v
    revert v
    decide
  have hg : ∀ i : Fin 3, stdSimplex.obj₀Equiv ((pushout.desc _ _ hw).app (op ⦋0⦌)
      ((pushout.inl _ _ : Δ[2] ⟶ rightHomCell.{u} 1).app _ (stdSimplex.obj₀Equiv.symm i))) =
        (SimplexCategory.σ (0 : Fin 2)).toOrderHom i := fun i ↦
    (congrArg (fun f ↦ stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
      (pushout.inl_desc _ _ hw)).trans rfl
  exact absurd ((hg 0).symm.trans
    ((congrArg (fun t ↦ stdSimplex.obj₀Equiv ((pushout.desc _ _ hw).app (op ⦋0⦌) t)) h).trans
      (hg 2))) (by decide)

theorem straighteningQFunctor_obj_zero (R : ∀ n, Rigidification (rightHomCell.{u} n)) :
    Nonempty ((straighteningQFunctor R).obj ⦋0⦌ ≅ Δ[0]) :=
  straighteningQ_zero (R 0)

theorem straighteningZ_stdSimplex (X : SSet.{u}) (x y : X _⦋0⦌) :
    Nonempty (straighteningZ stdSimplex X x y ≅ homR X x y) :=
  ⟨(Presheaf.uniqueExtensionAlongULiftYoneda (𝟭 SSet.{u})
    (Functor.rightUnitor stdSimplex.{u}).symm).symm.app _⟩

theorem straighteningOverPoint_stdSimplex (Q : SimplexCategory ⥤ SSet.{u}) (n : ℕ) :
    Nonempty ((straighteningOverPoint Q).obj Δ[n] ≅ Q.obj ⦋n⦌) :=
  ⟨(Presheaf.isExtensionAlongULiftYoneda Q).app ⦋n⦌⟩

theorem straighteningOverPoint_isLeftAdjoint (Q : SimplexCategory ⥤ SSet.{u}) :
    (straighteningOverPoint Q).IsLeftAdjoint :=
  haveI := Functor.instHasLeftKanExtension stdSimplex Q
  (@Presheaf.uliftYonedaAdjunction.{0} _ _ _ _ _ _ _ (stdSimplex.leftKanExtensionUnit Q)
    (Functor.instIsLeftKanExtensionLeftKanExtensionLeftKanExtensionUnit _ _)).isLeftAdjoint

end SSet

end

section

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet.RigidificationNecklaceExamples

def triEdge : Necklace :=
  ⟨3, {0, 2, 3}, by decide, by decide⟩

noncomputable def triEdgeIn :
    NecklaceIn (Δ[3] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm (Fin.last 3)) where
  toNecklace := triEdge
  map := Subcomplex.ι _
  map_first := rfl
  map_last := rfl

noncomputable def triEdgeFlag :
    FlaggedNecklace (Δ[3] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm (Fin.last 3)) 1 where
  toNecklaceIn := triEdgeIn
  flag := ![{0, 2, 3}, Finset.univ]
  flag_mono i j hij := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, Finset.subset_univ _, absurd hij (by decide), le_rfl]
  joins_eq := rfl
  flag_last := rfl

theorem triEdge_mem_not_mem :
    stdSimplex.objMk.{u} (n := ⦋3⦌) (m := op ⦋2⦌) ⟨![0, 1, 2], by decide⟩ ∈
        triEdge.toSubcomplex.obj (op ⦋2⦌) ∧
      stdSimplex.objMk.{u} (n := ⦋3⦌) (m := op ⦋2⦌) ⟨![0, 1, 3], by decide⟩ ∉
        triEdge.toSubcomplex.obj (op ⦋2⦌) := by
  refine ⟨fun c hc p q h ↦ ?_, fun h ↦ h 2 (by decide) 1 2 ⟨by decide, by decide⟩⟩
  revert c p q
  decide

theorem triEdgeIn_isTotallyNonDegenerate : triEdgeIn.{u}.IsTotallyNonDegenerate := by
  intro a _ b _ _ _ _
  rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
  intro k l hkl
  have hk : (k : ℕ) ≤ b - a := Nat.lt_succ_iff.mp k.isLt
  have hl : (l : ℕ) ≤ b - a := Nat.lt_succ_iff.mp l.isLt
  have hb : (b : ℕ) ≤ 3 := Nat.lt_succ_iff.mp b.isLt
  have hkl' : (k : ℕ) < l := hkl
  change min ((a : ℕ) + k) 3 < min ((a : ℕ) + l) 3
  omega

theorem triEdgeFlag_flag_strict : triEdgeFlag.{u}.flag 0 ≠ triEdgeFlag.{u}.flag 1 := by
  decide

end SSet.RigidificationNecklaceExamples

end

section

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SimplicialCategoryRigidificationLitModels

def wedgeTwoOne : SSet.Necklace where
  N := 3
  joins := {0, 2, 3}
  zero_mem := by decide
  last_mem := by decide

theorem beadSimplex_mem_nonDegenerate (T : SSet.Necklace) (a b : Fin (T.N + 1)) (hab : a ≤ b) :
    T.beadSimplex.{0} a b ∈ (Δ[T.N] : SSet.{0}).nonDegenerate ((b : ℕ) - a) := by
  rw [SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  intro k l hkl
  have hk := k.isLt
  have hl := l.isLt
  have hb := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  have hkl' : (k : ℕ) < l := hkl
  change min (a + (k : ℕ)) T.N < min (a + (l : ℕ)) T.N
  omega

def x0 : (Δ[3] : SSet.{0}) _⦋0⦌ := wedgeTwoOne.toSubcomplex.ι.app _ (wedgeTwoOne.vertex 0)

def x3 : (Δ[3] : SSet.{0}) _⦋0⦌ :=
  wedgeTwoOne.toSubcomplex.ι.app _ (wedgeTwoOne.vertex (Fin.last _))

def wedgeNecklaceIn : SSet.NecklaceIn (Δ[3] : SSet.{0}) x0 x3 where
  toNecklace := wedgeTwoOne
  map := wedgeTwoOne.toSubcomplex.ι
  map_first := rfl
  map_last := rfl

def wedgeOneTwo : SSet.Necklace where
  N := 3
  joins := {0, 1, 3}
  zero_mem := by decide
  last_mem := by decide

def oneTwoNecklaceIn : SSet.NecklaceIn (Δ[3] : SSet.{0}) x0 x3 where
  toNecklace := wedgeOneTwo
  map := wedgeOneTwo.toSubcomplex.ι
  map_first := rfl
  map_last := rfl

def vertexImage {x y : (Δ[3] : SSet.{0}) _⦋0⦌} (f : SSet.NecklaceIn (Δ[3] : SSet.{0}) x y)
    (j : Fin (f.toNecklace.N + 1)) : Fin 4 :=
  SSet.stdSimplex.asOrderHom (f.map.app _ (f.toNecklace.vertex j)) 0

def imageSet {x y : (Δ[3] : SSet.{0}) _⦋0⦌} (f : SSet.NecklaceIn (Δ[3] : SSet.{0}) x y)
    (S : Finset (Fin (f.toNecklace.N + 1))) : Set (ULift.{0} (Fin 4)) :=
  {k | ∃ j ∈ S, vertexImage f j = k.down}

def v0 : SimplicialThickening (ULift.{0} (Fin 4)) := ⟨⟨0⟩⟩

def v3 : SimplicialThickening (ULift.{0} (Fin 4)) := ⟨⟨3⟩⟩

def flagPath {n : ℕ} (F : SSet.FlaggedNecklace (Δ[3] : SSet.{0}) x0 x3 n) (k : Fin (n + 1)) :
    v0 ⟶ v3 where
  I := imageSet F.toNecklaceIn (F.flag k)
  left := ⟨0, F.joins_eq.ge.trans (F.flag_mono (Fin.zero_le k)) F.toNecklace.zero_mem,
    by simp only [vertexImage, F.map_first]; rfl⟩
  right := ⟨Fin.last _, F.joins_eq.ge.trans (F.flag_mono (Fin.zero_le k)) F.toNecklace.last_mem,
    by simp only [vertexImage, F.map_last]; rfl⟩
  left_le k _ := by change (0 : Fin 4) ≤ k.down; exact Fin.zero_le _
  le_right k _ := by change k.down ≤ (3 : Fin 4); exact Fin.le_last _

noncomputable def flagArrow (F : SSet.FlaggedNecklace (Δ[3] : SSet.{0}) x0 x3 1) :
    ((SSet.stdSimplexRigidification.{0} 3).obj x0 ⟶[SSet]
      (SSet.stdSimplexRigidification.{0} 3).obj x3) _⦋1⦌ :=
  (ComposableArrows.mk₁ (X₀ := flagPath F 0) (X₁ := flagPath F 1)
    (InducedCategory.homMk (homOfLE fun _ ⟨j, hj, e⟩ ↦
      ⟨j, F.flag_mono (Fin.zero_le 1) hj, e⟩)) : (nerve (v0 ⟶ v3)) _⦋1⦌)

def endPath (s : ((SSet.stdSimplexRigidification.{0} 3).obj x0 ⟶[SSet]
      (SSet.stdSimplexRigidification.{0} 3).obj x3) _⦋1⦌) (i : Fin 2) : v0 ⟶ v3 :=
  (show (nerve (v0 ⟶ v3)) _⦋1⦌ from s).obj i

def wedgeFlagged : SSet.FlaggedNecklace (Δ[3] : SSet.{0}) x0 x3 1 where
  toNecklaceIn := wedgeNecklaceIn
  flag := ![wedgeTwoOne.joins, Finset.univ]
  flag_mono := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; exact Finset.subset_univ _
  joins_eq := rfl
  flag_last := rfl

def oneTwoFlagged : SSet.FlaggedNecklace (Δ[3] : SSet.{0}) x0 x3 1 where
  toNecklaceIn := oneTwoNecklaceIn
  flag := ![wedgeOneTwo.joins, Finset.univ]
  flag_mono := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; exact Finset.subset_univ _
  joins_eq := rfl
  flag_last := rfl

theorem wedgeNecklaceIn_totallyNonDegenerate : wedgeNecklaceIn.IsTotallyNonDegenerate :=
  fun a _ b _ hab _ _ ↦ beadSimplex_mem_nonDegenerate wedgeTwoOne a b hab.le

theorem oneTwoNecklaceIn_totallyNonDegenerate : oneTwoNecklaceIn.IsTotallyNonDegenerate :=
  fun a _ b _ hab _ _ ↦ beadSimplex_mem_nonDegenerate wedgeOneTwo a b hab.le

theorem imageSet_wedge (S : Finset (Fin 4)) :
    imageSet wedgeNecklaceIn S = {k | k.down ∈ S} := by
  ext k
  exact ⟨fun ⟨_, hj, e⟩ ↦ by show k.down ∈ S; rw [← e]; exact hj, fun h ↦ ⟨k.down, h, rfl⟩⟩

theorem imageSet_oneTwo (S : Finset (Fin 4)) :
    imageSet oneTwoNecklaceIn S = {k | k.down ∈ S} := by
  ext k
  exact ⟨fun ⟨_, hj, e⟩ ↦ by show k.down ∈ S; rw [← e]; exact hj, fun h ↦ ⟨k.down, h, rfl⟩⟩

theorem wedgeTwoOne_first :
    flagArrow wedgeFlagged ∈ ((SSet.stdSimplexRigidification.{0} 3).obj x0 ⟶[SSet]
      (SSet.stdSimplexRigidification.{0} 3).obj x3).nonDegenerate 1 ∧
      (endPath (flagArrow wedgeFlagged) 0).I =
        {k | k.down ∈ ({0, 2, 3} : Finset (Fin 4))} ∧
      (endPath (flagArrow wedgeFlagged) 1).I = Set.univ ∧
      (endPath (flagArrow oneTwoFlagged) 0).I =
        {k | k.down ∈ ({0, 1, 3} : Finset (Fin 4))} ∧
      flagArrow wedgeFlagged ≠ flagArrow oneTwoFlagged := by
  have hs : (endPath (flagArrow wedgeFlagged) 0).I =
      {k | k.down ∈ ({0, 2, 3} : Finset (Fin 4))} := imageSet_wedge _
  have ht : (endPath (flagArrow wedgeFlagged) 1).I = Set.univ :=
    (imageSet_wedge _).trans (Set.eq_univ_of_forall fun k ↦
      show k.down ∈ (Finset.univ : Finset (Fin 4)) from Finset.mem_univ _)
  have hs' : (endPath (flagArrow oneTwoFlagged) 0).I =
      {k | k.down ∈ ({0, 1, 3} : Finset (Fin 4))} := imageSet_oneTwo _
  refine ⟨?_, hs, ht, hs', ?_⟩
  · rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion]
    rintro ⟨i, τ, hτ⟩
    fin_cases i
    rw [← hτ] at hs ht
    have hd : {k : ULift (Fin 4) | k.down ∈ ({0, 2, 3} : Finset (Fin 4))} = Set.univ := by
      rw [← hs, ← ht]; rfl
    have h : (⟨1⟩ : ULift (Fin 4)) ∈ {k : ULift (Fin 4) | k.down ∈ ({0, 2, 3} : Finset (Fin 4))} :=
      hd ▸ Set.mem_univ _
    exact absurd (show (1 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) from h) (by decide)
  · intro h
    have h0 := congrArg (fun s ↦ (endPath s 0).I) h
    simp only [hs, hs'] at h0
    have : (⟨2⟩ : ULift (Fin 4)) ∈ {k : ULift (Fin 4) | k.down ∈ ({0, 1, 3} : Finset (Fin 4))} :=
      h0 ▸ (show (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide)
    exact absurd (show (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) from this) (by decide)

theorem wedgeTwoOne_sep_joins :
    wedgeTwoOne.N ≠ 0 ∧ wedgeTwoOne.joins ≠ {0, Fin.last _} ∧
      wedgeTwoOne.joins ≠ Finset.univ := by
  refine ⟨by decide, ?_, ?_⟩
  · exact fun h ↦ absurd (show (2 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) from
      h ▸ (show (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide)) (by decide)
  · intro h
    have h1 : (1 : Fin 4) ∈ wedgeTwoOne.joins := h ▸ Finset.mem_univ _
    exact absurd (show (1 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) from h1) (by decide)

theorem wedgeTwoOne_sep_bead :
    wedgeTwoOne.beadSimplex.{0} 0 2 ∈ wedgeTwoOne.toSubcomplex.{0}.obj _ := by
  intro c hc p q h
  have hc' : c ∈ ({0, 2, 3} : Finset (Fin 4)) := hc
  have hp : ((SSet.stdSimplex.asOrderHom (wedgeTwoOne.beadSimplex.{0} 0 2) p : Fin 4) : ℕ) =
    min (0 + (p : ℕ)) 3 := rfl
  have hq : ((SSet.stdSimplex.asOrderHom (wedgeTwoOne.beadSimplex.{0} 0 2) q : Fin 4) : ℕ) =
    min (0 + (q : ℕ)) 3 := rfl
  have h1 := h.1
  have h2 := h.2
  rw [Fin.lt_def] at h1 h2
  have hqlt := q.isLt
  change (q : ℕ) < 2 - 0 + 1 at hqlt
  rw [hp] at h1
  rw [hq] at h2
  fin_cases c
  · exact absurd h1 (by simp)
  · exact absurd hc' (show (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) by decide)
  · change min (0 + (p : ℕ)) 3 < 2 at h1
    change 2 < min (0 + (q : ℕ)) 3 at h2
    omega
  · change min (0 + (p : ℕ)) 3 < 3 at h1
    change 3 < min (0 + (q : ℕ)) 3 at h2
    omega

theorem wedgeTwoOne_sep_edge :
    SSet.stdSimplex.objMk (n := ⦋3⦌) (m := op ⦋1⦌) ⟨![1, 3], by decide⟩ ∉
      wedgeTwoOne.toSubcomplex.{0}.obj _ :=
  fun h ↦ h 2 (by decide) 0 1 ⟨by decide, by decide⟩

theorem wedgeTwoOne_sep_ne_top : wedgeTwoOne.toSubcomplex.{0} ≠ ⊤ :=
  fun h ↦ wedgeTwoOne_sep_edge (h ▸ Set.mem_univ _)

end SimplicialCategoryRigidificationLitModels

namespace SimplicialCategoryRigidificationLitModels

open Canon.Models.SimplicialThickeningHoms

noncomputable def cDeltaZero : SSet.Rigidification (Δ[0] : SSet.{0}) :=
  SSet.stdSimplexRigidification 0

noncomputable def rigidificationDeltaTwo : SSet.Rigidification (Δ[2] : SSet.{0}) :=
  SSet.stdSimplexRigidification 2

theorem rigidificationDeltaTwo_obj_bijective : Function.Bijective rigidificationDeltaTwo.obj :=
  SSet.Rigidification.obj_bijective_stdSimplex 2 _

noncomputable def cDeltaThree : SSet.Rigidification (Δ[3] : SSet.{0}) :=
  SSet.stdSimplexRigidification 3

theorem cDeltaThree_carrier :
    cDeltaThree.carrier = SimplicialThickening (ULift.{0} (Fin 4)) :=
  rfl

theorem cDeltaThree_obj (k : Fin 4) :
    cDeltaThree.obj (SSet.stdSimplex.obj₀Equiv.{0}.symm k) =
      (⟨⟨k⟩⟩ : SimplicialThickening (ULift.{0} (Fin 4))) := by
  show (⟨⟨SSet.stdSimplex.obj₀Equiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm k)⟩⟩ :
    SimplicialThickening (ULift.{0} (Fin 4))) = _
  rw [Equiv.apply_symm_apply]

theorem cDeltaThree_sHom :
    (∀ a b : SimplicialThickening (ULift.{0} (Fin 4)), b.as < a.as → ∀ n,
      IsEmpty ((sHom (C := cDeltaThree.carrier) a b).obj n)) ∧
    ∀ a : SimplicialThickening (ULift.{0} (Fin 4)), ∀ n,
      Subsingleton ((sHom (C := cDeltaThree.carrier) a a).obj n) ∧
        Nonempty ((sHom (C := cDeltaThree.carrier) a a).obj n) :=
  ⟨sHom_isEmpty, sHom_self⟩

theorem cDeltaThree_square :
    squareSimplex.{0} ∈ (sHom (C := cDeltaThree.carrier)
      (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 4))) ⟨⟨3⟩⟩).nonDegenerate 2 :=
  squareSimplex_mem_nonDegenerate

theorem cDeltaThree_obj_bijective : Function.Bijective cDeltaThree.obj :=
  SSet.Rigidification.obj_bijective_stdSimplex 3 _

theorem rigidificationDeltaTwo_nonDegenerate_two (a b : rigidificationDeltaTwo.carrier) :
    (sHom a b).nonDegenerate 2 = ∅ :=
  sHom_nonDegenerate_two_of_three a b

theorem cDeltaThree_sep :
    (sHom (cDeltaThree.obj x0) (cDeltaThree.obj x3)).nonDegenerate 1 ≠ ∅ ∧
      (∀ a b : cDeltaZero.carrier, (sHom a b).nonDegenerate 1 = ∅) ∧
      (sHom (cDeltaThree.obj x0) (cDeltaThree.obj x3)).nonDegenerate 2 ≠ ∅ ∧
      ∀ a b : rigidificationDeltaTwo.carrier, (sHom a b).nonDegenerate 2 = ∅ :=
  ⟨Set.nonempty_iff_ne_empty.mp ⟨_, wedgeTwoOne_first.1⟩, sHom_nonDegenerate_one_of_unique,
    Set.nonempty_iff_ne_empty.mp ⟨_, squareSimplex_mem_nonDegenerate.{0}⟩,
    rigidificationDeltaTwo_nonDegenerate_two⟩

theorem cDeltaThree_map_δ_obj (k : Fin 3) :
    (SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).obj
      ⟨⟨k⟩⟩ = ⟨⟨(1 : Fin 4).succAbove k⟩⟩ :=
  rfl

theorem cDeltaThree_map_δ_obj_values :
    (SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).obj
        ⟨⟨0⟩⟩ = ⟨⟨0⟩⟩ ∧
      (SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).obj
        ⟨⟨1⟩⟩ = ⟨⟨2⟩⟩ ∧
      (SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).obj
        ⟨⟨2⟩⟩ = ⟨⟨3⟩⟩ ∧
      ∀ k, (SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).obj
        k ≠ ⟨⟨1⟩⟩ := by
  refine ⟨rfl, rfl, rfl, fun ⟨⟨k⟩⟩ h ↦ ?_⟩
  rw [cDeltaThree_map_δ_obj] at h
  fin_cases k <;> cases h

theorem cDeltaThree_map_δ_hom (n : SimplexCategoryᵒᵖ)
    (s : (sHom (C := rigidificationDeltaTwo.carrier) ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).obj n)
    (m : Fin (n.unop.len + 1)) :
    ((show ComposableArrows
        ((⟨⟨0⟩⟩ : cDeltaThree.carrier) ⟶ (⟨⟨3⟩⟩ : cDeltaThree.carrier)) n.unop.len from
      ((SSet.Rigidification.map (SSet.stdSimplex.δ 1) rigidificationDeltaTwo cDeltaThree).map
        ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app n s).obj m).I =
      (fun k : ULift.{0} (Fin 3) ↦ (⟨(1 : Fin 4).succAbove k.down⟩ : ULift.{0} (Fin 4))) ''
        ((show ComposableArrows
          ((⟨⟨0⟩⟩ : rigidificationDeltaTwo.carrier) ⟶ (⟨⟨2⟩⟩ : rigidificationDeltaTwo.carrier))
            n.unop.len from s).obj m).I :=
  rfl

end SimplicialCategoryRigidificationLitModels

end

section

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet

theorem Rigidification.unit_map {X Y : SSet.{u}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) (n : SimplexCategoryᵒᵖ) (σ : X.obj n) :
    EnrichedFunctor.comp SSet.{u} (R.unit.app n σ) (Rigidification.map f R S) =
      S.unit.app n (f.app n σ) :=
  R.fac (f ≫ S.unit) n σ

theorem Rigidification.map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Rigidification X) (S : Rigidification Y) (T : Rigidification Z) :
    Rigidification.map (f ≫ g) R T =
      (Rigidification.map f R S).comp SSet.{u} (Rigidification.map g S T) :=
  (R.uniq _ _ fun k σ ↦ by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u}
      (R.unit.app k σ) (R.desc (f ≫ S.unit))) (Rigidification.map g S T) = _
    rw [R.fac]
    exact S.fac (g ≫ T.unit) k (f.app k σ)).symm

theorem Rigidification.map_obj {X Y : SSet.{u}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) (x : X _⦋0⦌) :
    (Rigidification.map f R S).obj (R.obj x) = S.obj (f.app _ x) :=
  congrArg (fun F ↦ EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up 0)))
    (R.fac (f ≫ S.unit) (op ⦋0⦌) x)

theorem Rigidification.map_hom_inv {X Y : SSet.{u}} (e : X ≅ Y) (R : Rigidification X)
    (S : Rigidification Y) :
    (Rigidification.map e.hom R S).comp SSet.{u} (Rigidification.map e.inv S R) =
      EnrichedFunctor.id SSet.{u} R.carrier := by
  rw [← Rigidification.map_comp, e.hom_inv_id, Rigidification.map_id]

theorem stdSimplexRigidification_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    Rigidification.map (stdSimplex.map f) (stdSimplexRigidification.{u} n)
        (stdSimplexRigidification.{u} m) =
      SimplicialThickening.functor (ULift.orderIso.symm.toOrderEmbedding.toOrderHom.comp
        (f.toOrderHom.comp ULift.orderIso.toOrderEmbedding.toOrderHom)) := by
  rfl

theorem stdSimplexRigidification_map_σ_obj :
    (Rigidification.map (stdSimplex.σ 0) (stdSimplexRigidification.{u} 2)
        (stdSimplexRigidification.{u} 1)).obj ⟨⟨1⟩⟩ = ⟨⟨0⟩⟩ ∧
      (Rigidification.map (stdSimplex.σ 0) (stdSimplexRigidification.{u} 2)
        (stdSimplexRigidification.{u} 1)).obj ⟨⟨2⟩⟩ = ⟨⟨1⟩⟩ :=
  ⟨rfl, rfl⟩

theorem Rigidification.ofIso_carrier {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) :
    (Rigidification.ofIso e S).carrier = S.carrier :=
  rfl

theorem Rigidification.ofIso_unit {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) :
    (Rigidification.ofIso e S).unit = e.hom ≫ S.unit :=
  rfl

theorem Rigidification.ofIso_obj {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y)
    (x : X _⦋0⦌) : (Rigidification.ofIso e S).obj x = S.obj (e.hom.app _ x) :=
  rfl

theorem Rigidification.map_ofIso {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) :
    Rigidification.map e.hom (Rigidification.ofIso e S) S =
      EnrichedFunctor.id SSet.{u} S.carrier := by
  change S.desc (e.inv ≫ e.hom ≫ S.unit) = _
  rw [e.inv_hom_id_assoc, S.desc_unit]

theorem Rigidification.ofIso_map {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) :
    Rigidification.map e.inv S (Rigidification.ofIso e S) =
      EnrichedFunctor.id SSet.{u} S.carrier := by
  change S.desc (e.inv ≫ e.hom ≫ S.unit) = _
  rw [e.inv_hom_id_assoc, S.desc_unit]

noncomputable def rightHomCellZeroIso : rightHomCell.{u} 0 ≅ Δ[1] :=
  have := rightHomCell_zero_isIso_inl.{u}
  (asIso (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).symm

theorem Rigidification.ofIso_rightHomCell_zero :
    (Rigidification.ofIso rightHomCellZeroIso.{u} (stdSimplexRigidification.{u} 1)).obj
        (rightHomCell.source 0) = ⟨⟨0⟩⟩ ∧
      (Rigidification.ofIso rightHomCellZeroIso.{u} (stdSimplexRigidification.{u} 1)).obj
        (rightHomCell.target 0) = ⟨⟨1⟩⟩ := by
  have := rightHomCell_zero_isIso_inl.{u}
  have hinl : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      (inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app _
        ((pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0).app _ v) = v := fun v ↦
    congrArg (fun f : Δ[1] ⟶ Δ[1] ↦ f.app (op ⦋0⦌) v) (IsIso.hom_inv_id _)
  constructor
  · have hc := pushout.condition
      (f := (stdSimplex.face.{u} (Finset.univ.erase (Fin.last (0 + 1)))).ι)
      (g := SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))
    have hv := congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨_, (stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2
      (Finset.mem_erase.2 ⟨(show (0 : Fin 2) ≠ 1 by decide), Finset.mem_univ _⟩)⟩) hc
    rw [Rigidification.ofIso_obj, stdSimplexRigidification_obj]
    refine congrArg (fun k ↦ (⟨⟨k⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))) ?_
    exact (congrArg (fun t ↦ stdSimplex.obj₀Equiv
      ((inv (pushout.inl _ _ : Δ[1] ⟶ rightHomCell.{u} 0)).app (op ⦋0⦌) t)) hv.symm).trans
      ((congrArg stdSimplex.obj₀Equiv (hinl _)).trans (Equiv.apply_symm_apply _ _))
  · rw [Rigidification.ofIso_obj, stdSimplexRigidification_obj]
    refine congrArg (fun k ↦ (⟨⟨k⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))) ?_
    rw [rightHomCell.target]
    exact (congrArg stdSimplex.obj₀Equiv (hinl _)).trans (Equiv.apply_symm_apply _ _)

end SSet

end

section

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet

/-- The free simplicial category on `X`, generated by the thickenings of the simplices of `X`,
with its unit: a rigidification of `X`. -/
def Rigidification.free (X : SSet.{u}) : Rigidification X where
  carrier := FreeRigid.Carrier X
  unit := FreeRigid.unit X
  desc φ := FreeRigid.desc φ
  fac φ n σ := FreeRigid.unitFunctor_comp_desc φ (m := n.unop.len) σ
  uniq φ F hF := FreeRigid.desc_unique φ F fun {m} σ => hF (op ⦋m⦌) σ

/-- Every simplicial set has a rigidification. -/
theorem Rigidification.nonempty (X : SSet.{u}) : Nonempty (Rigidification X) :=
  ⟨Rigidification.free X⟩

/-- The objects of a rigidification of `X` are the vertices of `X`: the map from the vertices
to the objects is a bijection, for every rigidification of every simplicial set. -/
theorem Rigidification.obj_bijective {X : SSet.{u}} (R : Rigidification X) :
    Function.Bijective R.obj := by
  refine R.obj_bijective_of (Rigidification.free X) ⟨fun a b h ↦ ?_, fun c ↦ ?_⟩
  · have h' : FreeRigid.Carrier.of (FreeRigid.vtx X a ⟨⟨0⟩⟩) =
        FreeRigid.Carrier.of (FreeRigid.vtx X b ⟨⟨0⟩⟩) := h
    rw [FreeRigid.vtx_zero, FreeRigid.vtx_zero] at h'
    exact congrArg FreeRigid.Carrier.vertex h'
  · exact ⟨c.vertex, congrArg FreeRigid.Carrier.of (FreeRigid.vtx_zero c.vertex ⟨⟨0⟩⟩)⟩

end SSet

end

section

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet

/-- A necklace in a standard simplex runs upwards: the order of its vertices is that of the beads,
so it does not end below the vertex where it begins. -/
theorem NecklaceIn.first_le_last {n : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (f : NecklaceIn Δ[n] x y) :
    stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y := by
  let e (k : Fin f.toNecklace.N) : (Δ[f.toNecklace.N] : SSet.{u}) _⦋1⦌ :=
    stdSimplex.objMk ⟨![k.castSucc, k.succ], Fin.monotone_iff_le_succ.2 fun i ↦ by
      fin_cases i; exact k.castSucc_lt_succ.le⟩
  have he (k) : e k ∈ f.toNecklace.toSubcomplex.obj (op ⦋1⦌) := fun c _ p q h ↦ by
    have h1 (p : Fin 2) : k.castSucc ≤ stdSimplex.asOrderHom (e k) p ∧
        stdSimplex.asOrderHom (e k) p ≤ k.succ := by
      fin_cases p
      exacts [⟨le_rfl, k.castSucc_lt_succ.le⟩, ⟨k.castSucc_lt_succ.le, le_rfl⟩]
    have h2 := (h1 p).1.trans_lt h.1
    have h3 := h.2.trans_le (h1 q).2
    rw [Fin.lt_def] at h2 h3
    simp only [Fin.val_castSucc, Fin.val_succ] at h2 h3
    omega
  let g (k : Fin (f.toNecklace.N + 1)) : Fin (n + 1) :=
    stdSimplex.obj₀Equiv (f.map.app _ (f.toNecklace.vertex k))
  have hg : Monotone g := Fin.monotone_iff_le_succ.2 fun k ↦ by
    let τ := f.map.app (op ⦋1⦌) ⟨e k, he k⟩
    have h (i : Fin 2) : stdSimplex.asOrderHom τ i = g (stdSimplex.asOrderHom (e k) i) :=
      (congrArg stdSimplex.obj₀Equiv
        (NatTrans.naturality_apply f.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ⟨e k, he k⟩)).symm
    exact (h 0).symm.le.trans (((stdSimplex.asOrderHom τ).monotone (Fin.zero_le 1)).trans (h 1).le)
  simpa only [g, f.map_first, f.map_last] using hg (Fin.zero_le (Fin.last _))

/-- A flagged necklace runs in the direction of the maps between its ends: in a standard simplex
there is none from a vertex to a lower one. -/
theorem FlaggedNecklace.isEmpty_of_lt {n m : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌}
    (h : stdSimplex.obj₀Equiv y < stdSimplex.obj₀Equiv x) : IsEmpty (FlaggedNecklace Δ[n] x y m) :=
  ⟨fun F ↦ h.not_ge F.toNecklaceIn.first_le_last⟩

end SSet

end
