/-
Path transports with given values around closed curves.
-/
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# Path transports with given values around closed curves

A class modulo two on first homology is the transport around closed curves of a path transport,
and transports on the parts of an open partition come from one transport.

## Main results

* `PathTransport.exists_signEquiv_circleLoop`
* `PathTransport.exists_comap_eq_of_isOpen_partition`
-/

open CategoryTheory

noncomputable section

namespace PathTransport

variable {X : Type} [TopologicalSpace X]

/-- A class modulo two is the transport around closed curves of a path transport. -/
theorem exists_signEquiv_circleLoop (φ : Canon.singularHomology 1 X →+ ZMod 2) :
    ∃ τ : PathTransport X ℤˣ, ∀ γ : C(Circle, X),
      Canon.signEquiv (Additive.ofMul (τ.toFun (FundamentalGroup.circleLoop γ))) =
        φ (Canon.closedCurveClass γ) := by
  let c : X → ZerothHomotopy X := Quotient.mk (pathSetoid X)
  let rep : ZerothHomotopy X → X := Quotient.out
  let δ : ∀ (K : ZerothHomotopy X) (a : X), c a = K →
      (FundamentalGroupoid.mk (rep K) ⟶ FundamentalGroupoid.mk a) := fun K a h =>
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (Quotient.exact ((Quotient.out_eq K).trans h.symm)).somePath)
  let cls : ∀ (K : ZerothHomotopy X) {a b : X}, Path a b → c a = K → c b = K →
      FundamentalGroup X (rep K) := fun K {a b} γ ha hb =>
    FundamentalGroup.fromArrow (δ K a ha ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫ Groupoid.inv (δ K b hb))
  let val : ∀ (K : ZerothHomotopy X) {a b : X}, Path a b → c a = K → c b = K → ℤˣ :=
    fun K {a b} γ ha hb => Canon.signHom (rep K) φ (cls K γ ha hb)
  have hend : ∀ {a b : X}, Path a b → c b = c a := fun {a b} γ => Quotient.sound ⟨γ.symm⟩
  have htrans : ∀ (K : ZerothHomotopy X) {a b d : X} (γ : Path a b) (γ' : Path b d)
      (ha : c a = K) (hb : c b = K) (hd : c d = K),
      val K (γ.trans γ') ha hd = val K γ ha hb * val K γ' hb hd := by
    intro K a b d γ γ' ha hb hd
    have e : cls K (γ.trans γ') ha hd = cls K γ' hb hd * cls K γ ha hb := by
      show δ K a ha ≫ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ')) ≫
            Groupoid.inv (δ K d hd) =
        (δ K a ha ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
            Groupoid.inv (δ K b hb)) ≫
          δ K b hb ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') ≫
            Groupoid.inv (δ K d hd)
      simp [Category.assoc]
    show Canon.signHom _ φ _ = Canon.signHom _ φ _ * Canon.signHom _ φ _
    rw [e, map_mul]
    exact mul_comm _ _
  have hbase : ∀ {a b : X} (γ : Path a b) (K : ZerothHomotopy X) (ha : c a = K) (hb : c b = K),
      val (c a) γ rfl (hend γ) = val K γ ha hb := by
    intro a b γ K ha hb
    subst ha
    rfl
  refine ⟨{
    toFun := fun {a b} γ => val (c a) γ rfl (hend γ)
    map_trans := fun {a b d} γ γ' => ?_
    map_homotopic := fun {a b γ γ'} h => ?_ }, fun γ => ?_⟩
  · show val (c a) (γ.trans γ') rfl (hend (γ.trans γ')) =
      val (c a) γ rfl (hend γ) * val (c b) γ' rfl (hend γ')
    rw [htrans (c a) γ γ' rfl (hend γ) (hend (γ.trans γ')), hbase γ' (c a) (hend γ)
      (hend (γ.trans γ'))]
  · simp only [val, cls, Path.Homotopic.Quotient.eq.2 h]
  · show Canon.signEquiv (Additive.ofMul (Canon.signHom _ φ
      (cls (c (γ 1)) (FundamentalGroup.circleLoop γ) rfl rfl))) = _
    rw [Canon.signHom_apply, ofMul_toMul, AddEquiv.apply_symm_apply]
    refine congrArg φ (Canon.closedCurveClass_eq_loopClassHom
      (FundamentalGroup.representsLoop_iff_exists_hom.2 ⟨δ _ _ rfl, ?_⟩)).symm
    simp only [cls, FundamentalGroup.circleClass]
    simp [Category.assoc]

/-- Transports on the parts of an open partition come from one transport. -/
theorem exists_comap_eq_of_isOpen_partition {G : Type} [Group G] {ι : Type} {A : ι → Set X}
    (hA : ∀ l, IsOpen (A l)) (hd : ∀ l l' x, x ∈ A l → x ∈ A l' → l = l')
    (hcov : ∀ x, ∃ l, x ∈ A l) (τ : ∀ l, PathTransport (A l) G) :
    ∃ σ : PathTransport X G,
      ∀ l, σ.comap ⟨Subtype.val, continuous_subtype_val⟩ = τ l := by
  choose idx hidx using hcov
  have hclopen : ∀ l, IsClopen (A l) := fun l => by
    refine ⟨isOpen_compl_iff.1 ?_, hA l⟩
    rw [show (A l)ᶜ = ⋃ (l') (_ : l' ≠ l), A l' from Set.ext fun x => by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨idx x, fun e => h (e ▸ hidx x), hidx x⟩,
        fun ⟨l', hne, hl'⟩ h => hne (hd l' l x hl' h)⟩]
    exact isOpen_iUnion fun l' => isOpen_iUnion fun _ => hA l'
  have hmem : ∀ {a b : X} (γ : Path a b) t, γ t ∈ A (idx a) := fun {a b} γ t =>
    ((hclopen (idx a)).preimage γ.continuous).eq_univ
      ⟨0, show γ 0 ∈ A (idx a) from γ.source.symm ▸ hidx a⟩ |>.symm.subset (Set.mem_univ t)
  let part : ∀ (l : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ A l),
      Path (⟨γ 0, h 0⟩ : A l) ⟨γ 1, h 1⟩ := fun l {a b} γ h =>
    ⟨⟨fun t => ⟨γ t, h t⟩, γ.continuous.subtype_mk _⟩, rfl, rfl⟩
  have hval : ∀ {a b : X} (γ : Path a b) (l : ι) (h : ∀ t, γ t ∈ A l),
      (τ (idx a)).toFun (part (idx a) γ (hmem γ)) = (τ l).toFun (part l γ h) := by
    intro a b γ l h
    obtain rfl : idx a = l := hd _ _ a (hidx a) (γ.source ▸ h 0)
    rfl
  refine ⟨{
    toFun := fun {a b} γ => (τ (idx a)).toFun (part (idx a) γ (hmem γ))
    map_trans := fun {a b d} γ γ' => ?_
    map_homotopic := fun {a b γ γ'} h => ?_ }, fun l => ext' fun {a b} γ => ?_⟩
  · have h' : ∀ t, γ' t ∈ A (idx a) := fun t =>
      ((hclopen (idx a)).preimage γ'.continuous).eq_univ
        ⟨0, show γ' 0 ∈ A (idx a) from γ'.source.symm ▸ γ.target ▸ hmem γ 1⟩ |>.symm.subset
          (Set.mem_univ t)
    rw [hval γ' (idx a) h']
    let p := part (idx a) γ (hmem γ)
    let p' : Path (⟨γ 1, hmem γ 1⟩ : A (idx a)) ⟨γ' 1, h' 1⟩ :=
      ⟨(part (idx a) γ' h').toContinuousMap, Subtype.ext (γ'.source.trans γ.target.symm), rfl⟩
    refine Eq.trans ?_ ((τ (idx a)).map_trans p p' |>.trans
      (congrArg (_ * ·) ((τ (idx a)).toFun_congr p' (part (idx a) γ' h') fun _ => rfl)))
    refine (τ (idx a)).toFun_congr _ _ fun t => Subtype.ext ?_
    simp only [Path.trans_apply]
    show (γ.trans γ') t = _
    rw [Path.trans_apply]
    split_ifs <;> rfl
  · obtain ⟨F⟩ := h
    have hF : ∀ st, F st ∈ A (idx a) := fun st => by
      have h1 := ((hclopen (idx a)).preimage
        (F.continuous.comp (Continuous.prodMk_right st.1))).eq_univ
          ⟨0, show F (st.1, 0) ∈ A (idx a) from (F.source st.1).symm ▸ hidx a⟩
      exact h1.symm.subset (Set.mem_univ st.2)
    have hs : (⟨γ' 0, hmem γ' 0⟩ : A (idx a)) = ⟨γ 0, hmem γ 0⟩ :=
      Subtype.ext (γ'.source.trans γ.source.symm)
    have ht : (⟨γ' 1, hmem γ' 1⟩ : A (idx a)) = ⟨γ 1, hmem γ 1⟩ :=
      Subtype.ext (γ'.target.trans γ.target.symm)
    refine ((τ (idx a)).map_homotopic (γ' := (part (idx a) γ' (hmem γ')).cast hs.symm ht.symm)
      ⟨{ toFun := fun st => ⟨F st, hF st⟩
         continuous_toFun := F.continuous.subtype_mk _
         map_zero_left := fun t => Subtype.ext (F.apply_zero t)
         map_one_left := fun t => Subtype.ext (F.apply_one t)
         prop' := fun s t ht' => Subtype.ext ?_ }⟩).trans
      ((τ (idx a)).toFun_congr _ _ fun _ => rfl)
    rcases ht' with rfl | rfl
    · exact (F.source s).trans γ.source.symm
    · exact (F.target s).trans γ.target.symm
  · show (τ (idx a.1)).toFun (part (idx a.1) (γ.map continuous_subtype_val)
      (hmem (γ.map continuous_subtype_val))) = (τ l).toFun γ
    rw [hval (γ.map continuous_subtype_val) l fun t => (γ t).2]
    exact (τ l).toFun_congr _ _ fun _ => rfl

end PathTransport

end
