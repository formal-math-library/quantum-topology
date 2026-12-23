import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.GCentre.Regular
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# The Kirby colours of a spherical fusion graded category

The Kirby colour of degree `g` of a spherical `G`-fusion category is the formal sum
`∑ dim(S i) S i` over a representative family `S` of the simple objects of degree `g`.

* `DefectTQFT.KirbyColour.apply_id_eq_sum`: an additive cyclic function of endomorphisms takes
  on an object of degree `g` the sum of its values on the simple objects weighted by their
  multiplicities.
* `DefectTQFT.KirbyColour.sum_scalarDim_mul_finrank_tensor_right` and `…_left`: the sum of the
  dimensions weighted by fusion multiplicities.
* `DefectTQFT.KirbyColour.sum_scalarDim_smul_tensor_right` and `…_left`: the absorption rule
  behind the handle slide, a Kirby colour of degree `g` next to an object of degree `h` is the
  dimension of that object times the Kirby colour of the product degree.
* `DefectTQFT.KirbyColour.sum_scalarDim_sq_eq`: all components have the dimension of the neutral
  one.
* `DefectTQFT.KirbyColour.exists_equiv`, `DefectTQFT.KirbyColour.exists_equiv_dual`: independence
  of the representatives and the behaviour under reversal of a strand.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.KirbyColour

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {γ : Grading G C}

section Semisimple

variable {g : G} {n : ℕ} {S : Fin n → C} (hS : γ.IsRepresentativeSimples k g S)

include hS

/-- An object of degree `g` is split by finitely many sections and retractions through members
of a representative family of that degree. -/
theorem exists_splitting {X : C} (hX : γ.component g X) :
    ∃ (m : ℕ) (s : Fin m → Fin n) (p : ∀ a, X ⟶ S (s a)) (q : ∀ a, S (s a) ⟶ X),
      ∑ a, p a ≫ q a = 𝟙 X ∧ (∀ a, q a ≫ p a = 𝟙 (S (s a))) ∧
        ∀ a b, a ≠ b → q a ≫ p b = 0 := by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hS.exists_decomposition X hX
  refine ⟨m, s, fun a => e.hom ≫ b.π a, fun a => b.ι a ≫ e.inv, ?_, fun a => ?_, fun a c h => ?_⟩
  · calc ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [IsBilimit.total hb]; simp
  · simp
  · simp [bicone_ι_π_ne b h]

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)]

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- Between two members of a representative family the space of morphisms has dimension one
when they coincide and zero otherwise. -/
theorem finrank_hom_member (i j : Fin n) :
    finrank k (S i ⟶ S j) = if i = j then 1 else 0 :=
  Splitting.finrank_hom_of_orthogonal hS.end_scalar hS.eq_zero i j

/-- For a splitting of an object through a representative family, the dimension of the space of
morphisms from a member counts the summands of that member. -/
theorem finrank_hom_splitting {X : C} {m : ℕ} {s : Fin m → Fin n} {p : ∀ a, X ⟶ S (s a)}
    {q : ∀ a, S (s a) ⟶ X} (htot : ∑ a, p a ≫ q a = 𝟙 X)
    (hqp : ∀ a, q a ≫ p a = 𝟙 (S (s a))) (hne : ∀ a b, a ≠ b → q a ≫ p b = 0) (i : Fin n) :
    finrank k (S i ⟶ X) = (Finset.univ.filter fun a => s a = i).card := by
  classical
  let φ : (S i ⟶ X) ≃ₗ[k] (∀ a, S i ⟶ S (s a)) :=
    { toFun := fun f a => f ≫ p a
      map_add' := fun f f' => funext fun a => Preadditive.add_comp _ _ _ f f' (p a)
      map_smul' := fun c f => funext fun a => Linear.smul_comp _ _ _ c f (p a)
      invFun := fun h => ∑ a, h a ≫ q a
      left_inv := fun f => by
        simp only [Category.assoc, ← Preadditive.comp_sum, htot, Category.comp_id]
      right_inv := fun h => funext fun b => by
        simp only [Preadditive.sum_comp, Category.assoc]
        rw [Finset.sum_eq_single b (fun a _ hab => by rw [hne a b hab, comp_zero])
          (fun hb => absurd (Finset.mem_univ b) hb), hqp, Category.comp_id] }
  rw [φ.finrank_eq, finrank_pi_fintype, Finset.card_filter]
  exact Finset.sum_congr rfl fun a _ => (finrank_hom_member hS i (s a)).trans
    (if_congr eq_comm rfl rfl)

/-- For a splitting of an object through a representative family, the dimension of the space of
morphisms to a member counts the summands of that member. -/
theorem finrank_hom_to_splitting {X : C} {m : ℕ} {s : Fin m → Fin n} {p : ∀ a, X ⟶ S (s a)}
    {q : ∀ a, S (s a) ⟶ X} (htot : ∑ a, p a ≫ q a = 𝟙 X)
    (hqp : ∀ a, q a ≫ p a = 𝟙 (S (s a))) (hne : ∀ a b, a ≠ b → q a ≫ p b = 0) (i : Fin n) :
    finrank k (X ⟶ S i) = (Finset.univ.filter fun a => s a = i).card := by
  classical
  let φ : (X ⟶ S i) ≃ₗ[k] (∀ a, S (s a) ⟶ S i) :=
    { toFun := fun f a => q a ≫ f
      map_add' := fun f f' => funext fun a => Preadditive.comp_add _ _ _ (q a) f f'
      map_smul' := fun c f => funext fun a => Linear.comp_smul _ _ _ (q a) c f
      invFun := fun h => ∑ a, p a ≫ h a
      left_inv := fun f => by
        simp only [← Category.assoc, ← Preadditive.sum_comp, htot, Category.id_comp]
      right_inv := fun h => funext fun b => by
        simp only [Preadditive.comp_sum, ← Category.assoc]
        rw [Finset.sum_eq_single b (fun a _ hab => by rw [hne b a (Ne.symm hab), zero_comp])
          (fun hb => absurd (Finset.mem_univ b) hb), hqp, Category.id_comp] }
  rw [φ.finrank_eq, finrank_pi_fintype, Finset.card_filter]
  exact Finset.sum_congr rfl fun a _ => finrank_hom_member hS (s a) i

/-- Morphisms from and to a member of a representative family have spaces of the same
dimension. -/
theorem finrank_hom_comm {X : C} (hX : γ.component g X) (i : Fin n) :
    finrank k (X ⟶ S i) = finrank k (S i ⟶ X) := by
  obtain ⟨m, s, p, q, htot, hqp, hne⟩ := exists_splitting hS hX
  rw [finrank_hom_splitting hS htot hqp hne, finrank_hom_to_splitting hS htot hqp hne]

/-- An additive cyclic function of the endomorphisms of the objects of degree `g` takes on an
object of degree `g` the sum of its values on the members of a representative family, weighted
by their multiplicities. -/
theorem apply_id_eq_sum {M : Type*} [AddCommMonoid M] (t : ∀ X : C, (X ⟶ X) → M)
    (hadd : ∀ X : C, γ.component g X → ∀ f f' : X ⟶ X, t X (f + f') = t X f + t X f')
    (hzero : ∀ X : C, γ.component g X → t X 0 = 0)
    (hcyc : ∀ X Y : C, γ.component g X → γ.component g Y → ∀ (f : X ⟶ Y) (f' : Y ⟶ X),
      t X (f ≫ f') = t Y (f' ≫ f))
    {X : C} (hX : γ.component g X) :
    t X (𝟙 X) = ∑ i, finrank k (S i ⟶ X) • t (S i) (𝟙 (S i)) := by
  classical
  obtain ⟨m, s, p, q, htot, hqp, hne⟩ := exists_splitting hS hX
  let T : (X ⟶ X) →+ M :=
    { toFun := t X, map_zero' := hzero X hX, map_add' := hadd X hX }
  calc t X (𝟙 X) = T (∑ a, p a ≫ q a) := by rw [htot]; rfl
    _ = ∑ a, t (S (s a)) (𝟙 (S (s a))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ =>
          (hcyc X _ hX (hS.mem _) (p a) (q a)).trans (congrArg (t _) (hqp a))
    _ = ∑ i, finrank k (S i ⟶ X) • t (S i) (𝟙 (S i)) := by
        rw [← Finset.sum_fiberwise Finset.univ s]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [finrank_hom_splitting hS htot hqp hne i, Finset.sum_congr rfl
          (g := fun _ => t (S i) (𝟙 (S i))) fun a ha => by rw [(Finset.mem_filter.1 ha).2],
          Finset.sum_const]

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- An object of degree `g` whose endomorphisms are the scalars is isomorphic to a member of a
representative family of that degree. -/
theorem exists_iso_member {X : C} (hX : γ.component g X)
    (hend : Function.Bijective (algebraMap k (End X))) : ∃ i, Nonempty (X ≅ S i) := by
  classical
  obtain ⟨m, s, p, q, htot, hqp, hne⟩ := exists_splitting hS hX
  have hid : 𝟙 X ≠ 0 := TensorCat.id_ne_zero_of_bijective_algebraMap hend
  obtain ⟨a, ha⟩ : ∃ a, p a ≫ q a ≠ 0 := by
    by_contra h
    push Not at h
    exact hid (by rw [← htot]; exact Finset.sum_eq_zero fun a _ => h a)
  obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq hend (p a ≫ q a)
  have h1 : (p a ≫ q a) ≫ p a ≫ q a = p a ≫ q a := by
    rw [Category.assoc, reassoc_of% hqp a]
  rw [← hc] at h1 ha
  simp only [Linear.smul_comp, Category.id_comp, smul_smul] at h1
  have hcc : c * c = c := TensorCat.smul_id_injective k hid h1
  have hc1 : c = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 hcc).resolve_left
    fun h => ha (by rw [h, zero_smul])
  exact ⟨s a, ⟨⟨p a, q a, by rw [← hc, hc1, one_smul], hqp a⟩⟩⟩

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- Isomorphic members of a representative family have the same index. -/
theorem eq_of_iso {i j : Fin n} (e : S i ≅ S j) : i = j := by
  by_contra h
  refine TensorCat.id_ne_zero_of_bijective_algebraMap (hS.end_scalar i) ?_
  rw [← e.hom_inv_id, hS.eq_zero i j h e.hom, zero_comp]

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- Two representative families of the same degree differ by a renumbering and isomorphisms. -/
theorem exists_equiv {n' : ℕ} {S' : Fin n' → C} (hS' : γ.IsRepresentativeSimples k g S') :
    ∃ e : Fin n ≃ Fin n', ∀ i, Nonempty (S i ≅ S' (e i)) :=
  exists_equiv_of_forall_exists_iso
    (P := fun X => γ.component g X ∧ Function.Bijective (algebraMap k (End X)))
    (fun i => ⟨hS.mem i, hS.end_scalar i⟩) (fun _ _ h => eq_of_iso hS h.some)
    (fun _ h => exists_iso_member hS h.1 h.2) (fun i => ⟨hS'.mem i, hS'.end_scalar i⟩)
    (fun _ _ h => eq_of_iso hS' h.some) (fun _ h => exists_iso_member hS' h.1 h.2)

end Semisimple

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

omit [PivotalCategoryB C] in
/-- An object with scalar endomorphisms has a dual with scalar endomorphisms. -/
theorem bijective_algebraMap_end_rightDual {X : C}
    (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End (Xᘁ : C))) := by
  rw [bijective_algebraMap_end_iff_finrank] at h ⊢
  rw [← h, ← Semisimple.finrank_tensor_hom_unit (k := k) X (Xᘁ : C),
    (Semisimple.tensorRightHomLinearEquiv (k := k) (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)).finrank_eq]
  exact ((Linear.homCongr k (Iso.refl (Xᘁ : C)) (λ_ (Xᘁ : C))).finrank_eq).symm

variable [IsSpherical C] (hγ : γ.IsGFusion k)

include hγ

omit [MonoidalLinear k C] [IsSpherical C] in
/-- The dimension of an object of degree `g` is the sum of the dimensions of the members of a
representative family weighted by their multiplicities. -/
theorem scalarDim_eq_sum {g : G} {n : ℕ} {S : Fin n → C}
    (hS : γ.IsRepresentativeSimples k g S) {X : C} (hX : γ.component g X) :
    PivotalCategoryB.scalarDim k X =
      ∑ i, (finrank k (S i ⟶ X) : k) * PivotalCategoryB.scalarDim k (S i) := by
  have hfin := hγ.finite_hom
  have h := apply_id_eq_sum hS (fun Y f => PivotalCategoryB.scalarTrace k f)
    (fun _ _ => PivotalCategoryB.scalarTrace_add k hγ.unit_end)
    (fun Y _ => PivotalCategoryB.scalarTrace_zero k Y)
    (fun _ _ _ _ => PivotalCategoryB.scalarTrace_comp_comm k) hX
  simpa only [nsmul_eq_mul, ← PivotalCategoryB.scalarDim_eq_scalarTrace_id] using h

variable {g h : G} {n : ℕ} {S : Fin n → C} (hS : γ.IsRepresentativeSimples k g S)
  {Y : C} (hY : γ.component h Y)

include hS hY

/-- The multiplicities of an object `Z` of degree `g * h` in the products with `Y` of the simple
objects of degree `g`, weighted by their dimensions, add up to `dim Z * dim Y`. -/
theorem sum_scalarDim_mul_finrank_tensor_right {Z : C} (hZ : γ.component (g * h) Z) :
    ∑ i, PivotalCategoryB.scalarDim k (S i) * (finrank k (Z ⟶ S i ⊗ Y) : k) =
      PivotalCategoryB.scalarDim k Z * PivotalCategoryB.scalarDim k Y := by
  have hfin := hγ.finite_hom
  have hW : γ.component g (Z ⊗ (Yᘁ : C)) := by
    have h' := γ.tensor_mem hZ (γ.of_exactPairing_right Y (Yᘁ : C) hY)
    rwa [mul_inv_cancel_right] at h'
  rw [← PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end Y,
    ← PivotalCategoryB.scalarDim_tensor k hγ.unit_end, scalarDim_eq_sum hγ hS hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← finrank_hom_comm hS hW,
    (Semisimple.tensorRightHomLinearEquiv (k := k) Z (Yᘁ : C) Y (S i)).finrank_eq]

/-- The multiplicities of an object `Z` of degree `h * g` in the products of `Y` with the simple
objects of degree `g`, weighted by their dimensions, add up to `dim Z * dim Y`. -/
theorem sum_scalarDim_mul_finrank_tensor_left {Z : C} (hZ : γ.component (h * g) Z) :
    ∑ i, PivotalCategoryB.scalarDim k (S i) * (finrank k (Z ⟶ Y ⊗ S i) : k) =
      PivotalCategoryB.scalarDim k Z * PivotalCategoryB.scalarDim k Y := by
  have hfin := hγ.finite_hom
  have hW : γ.component g ((Yᘁ : C) ⊗ Z) := by
    have h' := γ.tensor_mem (γ.of_exactPairing_right Y (Yᘁ : C) hY) hZ
    rwa [inv_mul_cancel_left] at h'
  rw [mul_comm (PivotalCategoryB.scalarDim k Z),
    ← PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end Y,
    ← PivotalCategoryB.scalarDim_tensor k hγ.unit_end, scalarDim_eq_sum hγ hS hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← finrank_hom_comm hS hW,
    (Semisimple.tensorLeftHomLinearEquiv (k := k) Z Y (Yᘁ : C) (S i)).finrank_eq]

/-- **Absorption on the right.** For an additive cyclic function `t` of endomorphisms, the
Kirby colour of degree `g` tensored with `Y` of degree `h` has the value of `dim Y` times the
Kirby colour of degree `g * h`. This is the algebraic content of a handle slide. -/
theorem sum_scalarDim_smul_tensor_right {n' : ℕ} {S' : Fin n' → C}
    (hS' : γ.IsRepresentativeSimples k (g * h) S') {M : Type*} [AddCommGroup M] [Module k M]
    (t : ∀ X : C, (X ⟶ X) → M)
    (hadd : ∀ X : C, γ.component (g * h) X → ∀ f f' : X ⟶ X, t X (f + f') = t X f + t X f')
    (hzero : ∀ X : C, γ.component (g * h) X → t X 0 = 0)
    (hcyc : ∀ X X' : C, γ.component (g * h) X → γ.component (g * h) X' →
      ∀ (f : X ⟶ X') (f' : X' ⟶ X), t X (f ≫ f') = t X' (f' ≫ f)) :
    ∑ i, PivotalCategoryB.scalarDim k (S i) • t (S i ⊗ Y) (𝟙 _) =
      PivotalCategoryB.scalarDim k Y •
        ∑ j, PivotalCategoryB.scalarDim k (S' j) • t (S' j) (𝟙 _) := by
  have hfin := hγ.finite_hom
  rw [Finset.sum_congr rfl fun i _ => congrArg (PivotalCategoryB.scalarDim k (S i) • ·)
    (apply_id_eq_sum hS' t hadd hzero hcyc (γ.tensor_mem (hS.mem i) hY))]
  simp only [Finset.smul_sum, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, sum_scalarDim_mul_finrank_tensor_right hγ hS hY (hS'.mem j), mul_comm]

/-- **Absorption on the left.** For an additive cyclic function `t` of endomorphisms, an object
`Y` of degree `h` tensored with the Kirby colour of degree `g` has the value of `dim Y` times the
Kirby colour of degree `h * g`. -/
theorem sum_scalarDim_smul_tensor_left {n' : ℕ} {S' : Fin n' → C}
    (hS' : γ.IsRepresentativeSimples k (h * g) S') {M : Type*} [AddCommGroup M] [Module k M]
    (t : ∀ X : C, (X ⟶ X) → M)
    (hadd : ∀ X : C, γ.component (h * g) X → ∀ f f' : X ⟶ X, t X (f + f') = t X f + t X f')
    (hzero : ∀ X : C, γ.component (h * g) X → t X 0 = 0)
    (hcyc : ∀ X X' : C, γ.component (h * g) X → γ.component (h * g) X' →
      ∀ (f : X ⟶ X') (f' : X' ⟶ X), t X (f ≫ f') = t X' (f' ≫ f)) :
    ∑ i, PivotalCategoryB.scalarDim k (S i) • t (Y ⊗ S i) (𝟙 _) =
      PivotalCategoryB.scalarDim k Y •
        ∑ j, PivotalCategoryB.scalarDim k (S' j) • t (S' j) (𝟙 _) := by
  have hfin := hγ.finite_hom
  rw [Finset.sum_congr rfl fun i _ => congrArg (PivotalCategoryB.scalarDim k (S i) • ·)
    (apply_id_eq_sum hS' t hadd hzero hcyc (γ.tensor_mem hY (hS.mem i)))]
  simp only [Finset.smul_sum, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, sum_scalarDim_mul_finrank_tensor_left hγ hS hY (hS'.mem j), mul_comm]

omit hY

/-- The sum of the squares of the dimensions of the simple objects of a component is that of
the neutral component. -/
theorem sum_scalarDim_sq_eq {n' : ℕ} {S' : Fin n' → C}
    (hS' : γ.IsRepresentativeSimples k 1 S') :
    ∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2 =
      ∑ j, PivotalCategoryB.scalarDim k (S' j) ^ 2 := by
  have hfin := hγ.finite_hom
  set z := S ⟨0, hS.nonempty⟩
  have hz : PivotalCategoryB.scalarDim k z ≠ 0 :=
    hγ.scalarDim_ne_zero (TensorCat.id_ne_zero_of_bijective_algebraMap (hS.end_scalar _))
      fun f => (TensorCat.exists_smul_id_eq (hS.end_scalar _) f).imp fun _ hc => hc.symm
  refine mul_right_cancel₀ hz ?_
  calc (∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2) * PivotalCategoryB.scalarDim k z
      = ∑ i, ∑ j, PivotalCategoryB.scalarDim k (S i) * (PivotalCategoryB.scalarDim k (S' j) *
          (finrank k (z ⟶ S' j ⊗ S i) : k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, sum_scalarDim_mul_finrank_tensor_right hγ hS' (hS.mem i)
          (by rw [one_mul]; exact hS.mem _)]
        ring
    _ = ∑ j, ∑ i, PivotalCategoryB.scalarDim k (S' j) * (PivotalCategoryB.scalarDim k (S i) *
          (finrank k (z ⟶ S' j ⊗ S i) : k)) := by
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
    _ = (∑ j, PivotalCategoryB.scalarDim k (S' j) ^ 2) * PivotalCategoryB.scalarDim k z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_scalarDim_mul_finrank_tensor_left hγ hS (hS'.mem j)
          (by rw [one_mul]; exact hS.mem _)]
        ring

/-- The duals of a representative family of degree `g` are, up to isomorphism and renumbering, a
representative family of degree `g⁻¹`, with the same dimensions. -/
theorem exists_equiv_dual {n' : ℕ} {S' : Fin n' → C}
    (hS' : γ.IsRepresentativeSimples k g⁻¹ S') :
    ∃ e : Fin n ≃ Fin n', ∀ i, Nonempty (((S i)ᘁ : C) ≅ S' (e i)) ∧
      PivotalCategoryB.scalarDim k (S' (e i)) = PivotalCategoryB.scalarDim k (S i) := by
  have hfin := hγ.finite_hom
  obtain ⟨e, he⟩ := exists_equiv_of_forall_exists_iso
    (P := fun X => γ.component g⁻¹ X ∧ Function.Bijective (algebraMap k (End X)))
    (S := fun i => ((S i)ᘁ : C)) (S' := S')
    (fun i => ⟨γ.of_exactPairing_right (S i) ((S i)ᘁ : C) (hS.mem i),
      bijective_algebraMap_end_rightDual (hS.end_scalar i)⟩)
    (fun i j ⟨u⟩ => eq_of_iso hS (PivotalCategoryB.pivotalIso (S i) ≪≫
      rightDualIso (inferInstance : ExactPairing ((S i)ᘁ : C) (((S i)ᘁ : C)ᘁ : C))
        (exactPairingCongrLeft (Y := (S j : C)) u) ))
    (fun X hX => by
      have hd : γ.component g (Xᘁ : C) := by
        simpa only [inv_inv] using γ.of_exactPairing_right X (Xᘁ : C) hX.1
      obtain ⟨i, ⟨u⟩⟩ := exists_iso_member hS hd (bijective_algebraMap_end_rightDual hX.2)
      exact ⟨i, ⟨rightDualIso (PivotalCategoryB.leftDualPairing X)
        (exactPairingCongrLeft u)⟩⟩)
    (fun i => ⟨hS'.mem i, hS'.end_scalar i⟩) (fun _ _ h => eq_of_iso hS' h.some)
    (fun _ h => exists_iso_member hS' h.1 h.2)
  refine ⟨e, fun i => ⟨he i, ?_⟩⟩
  rw [← PivotalCategoryB.scalarDim_eq_of_iso k (he i).some,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end]

end DefectTQFT.KirbyColour
