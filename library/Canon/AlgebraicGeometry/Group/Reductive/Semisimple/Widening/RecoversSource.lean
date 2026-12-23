import Canon.AlgebraicGeometry.Group.Reductive.Semisimple.Sanity


universe u
open CategoryTheory
open AlgebraicGeometry.AffineGroupScheme.Example
  AlgebraicGeometry.AffineGroupScheme.ReductiveExample
  AlgebraicGeometry.AffineGroupScheme.TorusExample
noncomputable section
namespace AlgebraicGeometry.AffineGroupScheme.SemisimpleExample
variable (K : Type u) [Field K]
local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)


theorem exists_sub_algebraMap_mem_nilradical_muTwo
    (x : MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2))) :
    ∃ c : ZMod 2, x - algebraMap (ZMod 2) _ c ∈
      nilradical (MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2))) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    refine ⟨1, mem_nilradical.mpr ⟨2, ?_⟩⟩
    have hm : m * m = 1 := funext fun i => by
      change m i * m i = 1
      generalize m i = y
      revert y
      decide
    have ha : MonoidAlgebra.of (ZMod 2) _ m * MonoidAlgebra.of (ZMod 2) _ m = 1 := by
      rw [← map_mul, hm, map_one]
    have h2 : (2 : MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2))) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) _)) 2,
        show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    rw [map_one]
    linear_combination ha + (1 - MonoidAlgebra.of (ZMod 2) _ m) * h2
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩
  | smul r x hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨r * a, ?_⟩
    rw [map_mul, Algebra.smul_def, ← mul_sub]
    exact Ideal.mul_mem_left _ _ ha

theorem isCentralIsogeny_muTwo_toTrivial :
    AffineGroupScheme.IsConnected (diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2) ∧
      AffineGroupScheme.IsCentralIsogeny (SimplyConnectedCoverExample.toTrivial (ZMod 2)
        (diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2)) := by
  let A := MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2))
  let e := CommAlgCat.algEquivOfIso
    (diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).isoCoreprX
  have hmem : ∀ (P : PrimeSpectrum A) (x : A) (c : ZMod 2),
      x - algebraMap (ZMod 2) A c ∈ nilradical A → (x ∈ P.asIdeal ↔ c = 0) := by
    intro P x c h
    have hP := nilradical_le_prime P.asIdeal h
    constructor
    · intro hx
      by_contra hc
      have hu : IsUnit (algebraMap (ZMod 2) A c) := (IsUnit.mk0 c hc).map _
      exact P.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using sub_mem hx hP) hu)
    · rintro rfl
      simpa using hP
  have hsub : Subsingleton (PrimeSpectrum A) := ⟨fun P Q => PrimeSpectrum.ext <| Ideal.ext
    fun x => by
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_nilradical_muTwo x
      rw [hmem P x c hc, hmem Q x c hc]⟩
  have hconn : ConnectedSpace (PrimeSpectrum A) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  refine ⟨(PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).connectedSpace_iff.mp hconn,
    fun y => ⟨1, @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _⟩, ?_,
    fun R x _ => ⟨Subgroup.mem_top x, fun S _ h _ =>
      @Commute.all (∀ _ : Fin 1, rootsOfUnity 2 S) _ _ h⟩⟩
  exact Finite.of_injective (β := ∀ _ : Fin 1, rootsOfUnity 2 (AlgebraicClosure (ZMod 2)))
    (fun x => x.1) Subtype.val_injective

theorem not_isIso_muTwo_toTrivial :
    ¬ IsIso (SimplyConnectedCoverExample.toTrivial (ZMod 2)
      (diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2)) := by
  intro _
  let R := CommAlgCat.of (ZMod 2) (MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2)))
  let x := (diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).homEquiv (𝟙 R)
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((SimplyConnectedCoverExample.toTrivial (ZMod 2)
      (diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2)).app R)).1
  have hx : x = 1 := hinj (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
  have h0 := congrArg (fun y : ∀ _ : Fin 1, rootsOfUnity 2 R =>
    (((y 0 : rootsOfUnity 2 R) : Rˣ) : R)) hx
  have h1 : MonoidAlgebra.single
      (Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ZMod 2)) : Fin 1 → Multiplicative (ZMod 2))
      (1 : ZMod 2) = MonoidAlgebra.single 1 1 := h0
  have h2 := congrFun ((MonoidAlgebra.single_left_inj one_ne_zero).mp h1) 0
  simp only [Pi.mulSingle_eq_same, Pi.one_apply] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

theorem isSimplyConnected_trivialGroup_zmodTwo_of_nonsmooth_cover :
    AlgebraicGroup.IsSimplyConnected (trivialGroup (ZMod 2)) ∧
      ∃ (H : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
        (φ : H ⟶ trivialGroup (ZMod 2)),
        AffineGroupScheme.IsConnected H ∧ AffineGroupScheme.IsCentralIsogeny φ ∧ ¬ IsIso φ ∧
          ¬ AffineGroupScheme.IsSmooth H := by
  have hsc := isSimplyConnected_trivialGroup (ZMod 2)
  obtain ⟨hc, hφ⟩ := isCentralIsogeny_muTwo_toTrivial
  exact ⟨hsc, diagonalizableGroup (ZMod 2) (fun _ : Fin 1 => 2), inferInstance,
    SimplyConnectedCoverExample.toTrivial (ZMod 2) _, hc, hφ,
    not_isIso_muTwo_toTrivial, fun h =>
      not_isIso_muTwo_toTrivial (hsc.2.2 _ inferInstance _ h hc hφ)⟩


def prodMuTwo (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) :
    CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (G.obj R × (diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2).obj R)
  map φ := GrpCat.ofHom ((G.map φ).hom.prodMap
    ((diagonalizableGroup (ZMod 2) fun _ : Fin 1 => 2).map φ).hom)
  map_id R := by
    ext x <;>
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_id, Prod.map_id, id_eq, MonoidHom.id_apply]
  map_comp φ ψ := by
    ext x <;>
    simp only [Functor.map_comp, GrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_comp, Prod.map_fst, Prod.map_snd, Function.comp_apply]

def prodMuTwoFst (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) : prodMuTwo G ⟶ G where
  app _ := GrpCat.ofHom (MonoidHom.fst _ _)
  naturality _ _ _ := rfl

section ProdMuTwo

open scoped TensorProduct

variable (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0})

def prodMuTwoCorepresentableBy {A : CommAlgCat.{0} (ZMod 2)}
    (E : (G ⋙ forget GrpCat).CorepresentableBy A) :
    (prodMuTwo G ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of (ZMod 2) (A ⊗[ZMod 2]
        MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2)))) where
  homEquiv {R} :=
    { toFun f := (E.homEquiv
          (CommAlgCat.ofHom (f.hom.comp (Algebra.TensorProduct.includeLeft (S := ZMod 2)))),
        (diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).homEquiv
          (CommAlgCat.ofHom (f.hom.comp Algebra.TensorProduct.includeRight)))
      invFun x := CommAlgCat.ofHom (Algebra.TensorProduct.productMap
        (E.homEquiv.symm x.1).hom
        ((diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).homEquiv.symm x.2).hom)
      left_inv f := by
        refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun a b => ?_)
        simp only [Equiv.symm_apply_apply, CommAlgCat.hom_ofHom,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_comp, Function.comp_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      right_inv x := by
        refine Prod.ext ?_ ?_
        · simp only [CommAlgCat.hom_ofHom, Algebra.TensorProduct.productMap_left,
            CommAlgCat.ofHom_hom, Equiv.apply_symm_apply]
        · simp only [CommAlgCat.hom_ofHom, Algebra.TensorProduct.productMap_right,
            CommAlgCat.ofHom_hom, Equiv.apply_symm_apply] }
  homEquiv_comp {R S} f g := by
    refine Prod.ext ?_ ?_
    · exact E.homEquiv_comp f
        (CommAlgCat.ofHom (g.hom.comp (Algebra.TensorProduct.includeLeft (S := ZMod 2))))
    · exact (diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).homEquiv_comp f
        (CommAlgCat.ofHom (g.hom.comp Algebra.TensorProduct.includeRight))

instance [(G ⋙ forget GrpCat).IsCorepresentable] :
    (prodMuTwo G ⋙ forget GrpCat).IsCorepresentable :=
  (prodMuTwoCorepresentableBy G (G ⋙ forget GrpCat).corepresentableBy).isCorepresentable

theorem isCentralIsogeny_prodMuTwoFst [(G ⋙ forget GrpCat).IsCorepresentable]
    (hc : AffineGroupScheme.IsConnected G) :
    AffineGroupScheme.IsConnected (prodMuTwo G) ∧
      AffineGroupScheme.IsCentralIsogeny (prodMuTwoFst G) := by
  let A := (G ⋙ forget GrpCat).coreprX
  let B := MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2))
  let e := CommAlgCat.algEquivOfIso
    (prodMuTwoCorepresentableBy G (G ⋙ forget GrpCat).corepresentableBy).isoCoreprX
  let ε : B →ₐ[ZMod 2] ZMod 2 := MonoidAlgebra.lift (ZMod 2) (ZMod 2) _ 1
  let π : A ⊗[ZMod 2] B →ₐ[ZMod 2] A :=
    Algebra.TensorProduct.productMap (AlgHom.id _ A) ((Algebra.ofId (ZMod 2) A).comp ε)
  let s : A →ₐ[ZMod 2] A ⊗[ZMod 2] B := Algebra.TensorProduct.includeLeft
  have key : ∀ t, t - s (π t) ∈ nilradical (A ⊗[ZMod 2] B) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_nilradical_muTwo b
      have hεc : ε b = c := by
        have h := (mem_nilradical.mp hc).map ε
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
        exact sub_eq_zero.mp h.eq_zero
      have h1 : a ⊗ₜ[ZMod 2] b = s a * Algebra.TensorProduct.includeRight b := by
        simp [s, Algebra.TensorProduct.tmul_mul_tmul]
      have h2 : s (π (a ⊗ₜ[ZMod 2] b)) =
          s a * Algebra.TensorProduct.includeRight (algebraMap (ZMod 2) B c) := by
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul]
        simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, hεc,
          AlgHom.commutes]
      rw [h2, h1, ← mul_sub, ← map_sub]
      exact Ideal.mul_mem_left _ _ (mem_nilradical.mpr ((mem_nilradical.mp hc).map _))
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy
  have hsurj : Function.Surjective (PrimeSpectrum.comap π.toRingHom) := fun Q =>
    ⟨PrimeSpectrum.comap s.toRingHom Q, PrimeSpectrum.ext (Ideal.ext fun t => by
      have hn := nilradical_le_prime Q.asIdeal (key t)
      change s (π t) ∈ Q.asIdeal ↔ _
      constructor
      · intro h
        have := add_mem hn h
        rwa [sub_add_cancel] at this
      · intro h
        have := sub_mem h hn
        rwa [sub_sub_cancel] at this)⟩
  have : ConnectedSpace (PrimeSpectrum A) := hc
  have hconn : ConnectedSpace (PrimeSpectrum (A ⊗[ZMod 2] B)) :=
    hsurj.connectedSpace (PrimeSpectrum.continuous_comap _)
  refine ⟨(PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).connectedSpace_iff.mp hconn,
    fun g => ⟨(g, 1), rfl⟩, ?_, fun R x hx => ⟨Subgroup.mem_top x, fun S f h _ => ?_⟩⟩
  · exact Finite.of_injective (β := ∀ _ : Fin 1, rootsOfUnity 2 (AlgebraicClosure (ZMod 2)))
      (fun x => x.1.2) fun x y h => Subtype.ext
        (Prod.ext ((MonoidHom.mem_ker.mp x.2).trans (MonoidHom.mem_ker.mp y.2).symm) h)
  · have h1 : x.1 = 1 := MonoidHom.mem_ker.mp hx
    show ((prodMuTwo G).map f).hom x * h = h * ((prodMuTwo G).map f).hom x
    refine Prod.ext ?_ ?_
    · change (G.map f).hom x.1 * h.1 = h.1 * (G.map f).hom x.1
      rw [h1, map_one, one_mul, mul_one]
    · exact @Commute.all (∀ _ : Fin 1, rootsOfUnity 2 S) _ _ _

theorem not_isIso_prodMuTwoFst [(G ⋙ forget GrpCat).IsCorepresentable] :
    ¬ IsIso (prodMuTwoFst G) := by
  intro _
  let R := CommAlgCat.of (ZMod 2) (MonoidAlgebra (ZMod 2) (Fin 1 → Multiplicative (ZMod 2)))
  let x := (diagonalizableGroupCorepresentableBy (ZMod 2) fun _ : Fin 1 => 2).homEquiv (𝟙 R)
  have hinj := (ConcreteCategory.bijective_of_isIso ((prodMuTwoFst G).app R)).1
  have hx : x = 1 := congrArg Prod.snd
    (@hinj (((1 : G.obj R), x) : (prodMuTwo G).obj R) 1 rfl)
  have h0 := congrArg (fun y : ∀ _ : Fin 1, rootsOfUnity 2 R =>
    (((y 0 : rootsOfUnity 2 R) : Rˣ) : R)) hx
  have h1 : MonoidAlgebra.single
      (Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ZMod 2)) : Fin 1 → Multiplicative (ZMod 2))
      (1 : ZMod 2) = MonoidAlgebra.single 1 1 := h0
  have h2 := congrFun ((MonoidAlgebra.single_left_inj one_ne_zero).mp h1) 0
  simp only [Pi.mulSingle_eq_same, Pi.one_apply] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

theorem not_forall_isIso_zmodTwo [(G ⋙ forget GrpCat).IsCorepresentable]
    (hc : AffineGroupScheme.IsConnected G) :
    ¬ ∀ (H : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
      (φ : H ⟶ G), AffineGroupScheme.IsConnected H → AffineGroupScheme.IsCentralIsogeny φ →
        IsIso φ :=
  fun h => not_isIso_prodMuTwoFst G
    (h _ inferInstance _ (isCentralIsogeny_prodMuTwoFst G hc).1
      (isCentralIsogeny_prodMuTwoFst G hc).2)

theorem isSimplyConnected_zmodTwo_not_isSmooth_prodMuTwo
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : AlgebraicGroup.IsSimplyConnected G) :
    AffineGroupScheme.IsConnected (prodMuTwo G) ∧
      AffineGroupScheme.IsCentralIsogeny (prodMuTwoFst G) ∧
      ¬ IsIso (prodMuTwoFst G) ∧
      ¬ AffineGroupScheme.IsSmooth (prodMuTwo G) := by
  obtain ⟨hc, hφ⟩ := isCentralIsogeny_prodMuTwoFst G hG.2.1
  exact ⟨hc, hφ, not_isIso_prodMuTwoFst G, fun hs =>
    not_isIso_prodMuTwoFst G (hG.2.2 _ inferInstance _ hs hc hφ)⟩

end ProdMuTwo

end AlgebraicGeometry.AffineGroupScheme.SemisimpleExample
end
