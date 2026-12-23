import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Sanity
import Canon.Lemmas.FurtherTheory.StolzTeichner.RingMaps
import Canon.Lemmas.FurtherNotions.FunctionRing.CompactOpen
import Canon.Lemmas.FurtherNotions.FunctionRing.Sums

/-!
# Tests for function ring spectra and cohomology rings

The functions on the empty space, on a point, on a disjoint sum and on a contractible space, with
the sphere spectrum `S` as the example: `S⁰([0, 1]) = ℤ` and `S⁰(K) = ℤ × ℤ` for a space `K` with
two points.
-/

namespace FurtherTheory

open CategoryTheory Limits Opposite FurtherNotions Topology

namespace FunctionRing

variable (A B : OrthogonalRing) (L M : TopCat.{0})

/-- The value of a function on a point, as an isomorphism of ring spectra. -/
noncomputable def pointIso : (functionRing.obj A).obj (op (.of PUnit)) ≅ A where
  hom :=
    { f n b := DFunLike.coe (F := MapSpace PUnit (A.X n)) b PUnit.unit
      continuous_f _ := (MapSpace.continuous_iff.1 continuous_id (K := .of PUnit) (.id _)).comp
        (continuous_id.prodMk continuous_const)
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }
  inv :=
    { f n b := (⟨fun _ => b, continuous_const.continuousGeneratedBy⟩ : MapSpace PUnit (A.X n))
      continuous_f _ := MapSpace.continuous_iff.2 fun _ => continuous_fst
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }
  hom_inv_id := orthogonalRing_hom_ext fun _ _ => MapSpace.ext fun _ => rfl
  inv_hom_id := orthogonalRing_hom_ext fun _ _ => rfl

/-- Example: functions on a point with values in `A` are `A` itself. -/
theorem nonempty_point_iso : Nonempty ((functionRing.obj A).obj (op (.of PUnit)) ≅ A) :=
  ⟨pointIso A⟩

/-- Maps of ring spectra from `B` to `A^L` are the families, indexed by the points of `L`, of maps
from `B` to the functions on a point that are continuous along maps from compact Hausdorff spaces to
`L`. -/
theorem exists_equiv_family :
    ∃ e : (B ⟶ (functionRing.obj A).obj (op L)) ≃
      {f : L → (B ⟶ (functionRing.obj A).obj (op (.of PUnit))) //
        ∀ (K : CompHaus.{0}) (p : C(K, L)) n,
          Continuous fun q : K × B.X n => (f (p q.1)).f n q.2},
      ∀ φ x, (e φ).1 x = φ ≫ (functionRing.obj A).map (TopCat.ofHom (.const PUnit x)).op := by
  let g (f : L → (B ⟶ (functionRing.obj A).obj (op (.of PUnit)))) (x : L) : B ⟶ A :=
    f x ≫ (pointIso A).hom
  have hg {f} (hf : ∀ (K : CompHaus.{0}) (p : C(K, L)) n,
      Continuous fun q : K × B.X n => (f (p q.1)).f n q.2) {K : CompHaus.{0}} (p : C(K, L)) n :
      Continuous fun q : K × B.X n => (g f (p q.1)).f n q.2 :=
    ((pointIso A).hom.continuous_f n).comp (hf K p n)
  exact ⟨{
    toFun φ := ⟨fun x => φ ≫ (functionRing.obj A).map (TopCat.ofHom (.const PUnit x)).op,
      fun K p n => ((pointIso A).inv.continuous_f n).comp
        ((MapSpace.continuous_iff.1 (φ.continuous_f n) p).comp continuous_swap)⟩
    invFun f :=
      { f n b := (⟨fun x => (g f.1 x).f n b, fun K p =>
          (hg f.2 p n).comp (continuous_id.prodMk continuous_const)⟩ : MapSpace L (A.X n))
        continuous_f n := MapSpace.continuous_iff.2 fun p => (hg f.2 p n).comp continuous_swap
        f_base n := MapSpace.ext fun x => (g f.1 x).f_base n
        f_act n C b := MapSpace.ext fun x => (g f.1 x).f_act n C b
        f_σ n m l h b v := MapSpace.ext fun x => (g f.1 x).f_σ n m l h b v
        f_μ n m l h b c := MapSpace.ext fun x => (g f.1 x).f_μ n m l h b c
        f_ι := MapSpace.ext fun x => (g f.1 x).f_ι }
    left_inv φ := orthogonalRing_hom_ext fun _ _ => rfl
    right_inv f := Subtype.ext (funext fun x => orthogonalRing_hom_ext fun _ _ => rfl) },
    fun _ _ => rfl⟩

/-- For a compactly generated Hausdorff space `L`, such as a compact one, the spaces of `A^L` are
the spaces of continuous maps from `L` with the compact-open topology, and the structure of `A^L` is
the pointwise one. -/
theorem exists_homeomorph_continuousMap [T2Space L] [CompactlyGeneratedSpace L] :
    ∃ e : ∀ n, ((functionRing.obj A).obj (op L)).X n ≃ₜ C(L, A.X n), ∀ x : L,
      (∀ n m k h f g, e k (((functionRing.obj A).obj (op L)).μ n m k h f g) x =
        A.μ n m k h (e n f x) (e m g x)) ∧
      e 0 ((functionRing.obj A).obj (op L)).ι x = A.ι ∧
      (∀ n C f, e n (((functionRing.obj A).obj (op L)).act n C f) x = A.act n C (e n f x)) ∧
      ∀ n m k h f v, e k (((functionRing.obj A).obj (op L)).σ n m k h f v) x =
        A.σ n m k h (e n f x) v :=
  ⟨fun n => FurtherNotions.FunctionRing.homeomorphContinuousMap L (A.X n), fun _ =>
    ⟨fun _ _ _ _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩

/-- Functions on a non-empty space form a commutative ring spectrum if and only if their values
do. -/
theorem isCommutativeRing_iff [Nonempty L] :
    IsCommutativeRing ((functionRing.obj A).obj (op L)) ↔ IsCommutativeRing A := by
  refine ⟨fun h n m k e e' x y => ?_, fun h => (commutativeFunctionRing.obj ⟨A, h⟩).obj (op L) |>.2⟩
  let c {i} (z : A.X i) : MapSpace L (A.X i) := ⟨fun _ => z, continuous_const.continuousGeneratedBy⟩
  exact DFunLike.congr_fun (F := MapSpace L (A.X k)) (h n m k e e' (c x) (c y))
    (Classical.arbitrary L)

/-- Functions on the empty space are the terminal ring spectrum. -/
theorem nonempty_isTerminal_empty :
    Nonempty (IsTerminal ((functionRing.obj A).obj (op (.of PEmpty)))) :=
  FurtherNotions.FunctionRing.nonempty_isTerminal_empty A

/-- Functions on a disjoint sum are pairs of functions on the summands. -/
theorem nonempty_isLimit_sum :
    Nonempty (IsLimit (BinaryFan.mk
      ((functionRing.obj A).map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(L, L ⊕ M))).op)
      ((functionRing.obj A).map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(M, L ⊕ M))).op))) :=
  FurtherNotions.FunctionRing.nonempty_isLimit_sum L M A

section CohomologyRing

variable {R S T : CommutativeRingSpectrum}

theorem ofLoop_eq_iff {n : ℕ} (hn : 2 ≤ n) {p q : GenLoop (Fin n) (R.obj.X n) (R.obj.base n)} :
    HomotopyRing.ofLoop rfl hn p = HomotopyRing.ofLoop rfl hn q ↔ ∃ m, GenLoop.Homotopic
      (stabLoops (X := R.obj.toMatrixGroupSpectrum) p m) (stabLoops q m) :=
  (HomotopyRing.mk_eq_mk_iff (p := ⟨⟨n, hn⟩, p⟩) (q := ⟨⟨n, hn⟩, q⟩)).trans (loopClass_eq_iff hn)

/-- Loops that become homotopic after some stabilisations stay so after further ones. -/
theorem homotopic_stabLoops {X : OrthogonalSpectrum.{0}} {n m k : ℕ}
    {p q : GenLoop (Fin n) (X.X n) (X.base n)}
    (h : GenLoop.Homotopic (stabLoops p m) (stabLoops q m)) (hk : m ≤ k) :
    GenLoop.Homotopic (stabLoops p k) (stabLoops q k) := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact Quotient.exact (congrArg stabMap (Quotient.sound ih))

/-- Elements of the homotopy rings of two ring spectra are the classes of loops at one level. -/
theorem exists_ofLoop_pair (x : homotopyRing.obj S) (y : homotopyRing.obj T) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (p : GenLoop (Fin n) (S.obj.X n) (S.obj.base n))
      (q : GenLoop (Fin n) (T.obj.X n) (T.obj.base n)),
      HomotopyRing.ofLoop rfl hn p = x ∧ HomotopyRing.ofLoop rfl hn q = y := by
  have key : ∀ {C : CommutativeRingSpectrum} {a b : ℕ} (h : a = b) (ha : 2 ≤ a)
      (r : GenLoop (Fin a) (C.obj.X a) (C.obj.base a)),
      ∃ r' : GenLoop (Fin b) (C.obj.X b) (C.obj.base b),
        HomotopyRing.ofLoop rfl (h ▸ ha) r' = HomotopyRing.ofLoop rfl ha r := by
    rintro _ _ _ rfl ha r
    exact ⟨r, rfl⟩
  have stab {C : CommutativeRingSpectrum} {a : ℕ} (ha : 2 ≤ a)
      (r : GenLoop (Fin a) (C.obj.X a) (C.obj.base a)) (b : ℕ) :
      HomotopyRing.ofLoop rfl (ha.trans (a.le_add_right b))
        (stabLoops (X := C.obj.toMatrixGroupSpectrum) r b) = HomotopyRing.ofLoop rfl ha r :=
    (HomotopyRing.mk_eq_mk_iff (p := ⟨⟨a + b, ha.trans (a.le_add_right b)⟩, _⟩)
      (q := ⟨⟨a, ha⟩, r⟩)).2 (loopClass_stabLoops (X := C.obj.toMatrixGroupSpectrum) ha r b)
  obtain ⟨⟨⟨n, hn⟩, p⟩, rfl⟩ := HomotopyRing.mk_surjective x
  obtain ⟨⟨⟨m, hm⟩, q⟩, rfl⟩ := HomotopyRing.mk_surjective y
  obtain ⟨q', hq'⟩ := key (Nat.add_comm m n) (hm.trans (m.le_add_right n))
    (stabLoops (X := T.obj.toMatrixGroupSpectrum) q n)
  exact ⟨n + m, hn.trans (n.le_add_right m), stabLoops (X := S.obj.toMatrixGroupSpectrum) p m, q',
    stab hn p m, hq'.trans (stab hm q n)⟩

/-- The homotopy ring of a product of ring spectra is the product of the homotopy rings. -/
theorem bijective_of_isHomeomorph (φ : R ⟶ S) (ψ : R ⟶ T)
    (h : ∀ n, IsHomeomorph fun x : R.obj.X n => (φ.hom.f n x, ψ.hom.f n x)) :
    Function.Bijective fun x => (homotopyRing.map φ x, homotopyRing.map ψ x) := by
  let e (n : ℕ) : R.obj.X n ≃ₜ S.obj.X n × T.obj.X n := (h n).homeomorph
  have hφ {n : ℕ} (hn : 2 ≤ n) (p : GenLoop (Fin n) (R.obj.X n) (R.obj.base n)) :
      homotopyRing.map φ (HomotopyRing.ofLoop rfl hn p) =
        HomotopyRing.ofLoop rfl hn (mapLoop φ.hom.toHom p) :=
    HomotopyRing.mapHom_mk φ ⟨⟨n, hn⟩, p⟩
  have hψ {n : ℕ} (hn : 2 ≤ n) (p : GenLoop (Fin n) (R.obj.X n) (R.obj.base n)) :
      homotopyRing.map ψ (HomotopyRing.ofLoop rfl hn p) =
        HomotopyRing.ofLoop rfl hn (mapLoop ψ.hom.toHom p) :=
    HomotopyRing.mapHom_mk ψ ⟨⟨n, hn⟩, p⟩
  refine ⟨fun x y hxy => ?_, fun ⟨x, y⟩ => ?_⟩
  · obtain ⟨n, hn, p, q, rfl, rfl⟩ := HomotopyRing.exists_mk_pair x y
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    obtain ⟨a, h₁⟩ := (ofLoop_eq_iff hn).1 ((hφ hn p).symm.trans (h₁.trans (hφ hn q)))
    obtain ⟨b, h₂⟩ := (ofLoop_eq_iff hn).1 ((hψ hn p).symm.trans (h₂.trans (hψ hn q)))
    have h₁ := homotopic_stabLoops h₁ (le_max_left a b)
    have h₂ := homotopic_stabLoops h₂ (le_max_right a b)
    rw [← mapLoop_stabLoops, ← mapLoop_stabLoops] at h₁ h₂
    obtain ⟨F⟩ := h₁
    obtain ⟨G⟩ := h₂
    refine (ofLoop_eq_iff hn).2 ⟨max a b, ⟨⟨⟨⟨fun t => (e _).symm (F t, G t),
      (e _).symm.continuous.comp (F.continuous.prodMk G.continuous)⟩, fun t => ?_, fun t => ?_⟩,
      fun s t ht => ?_⟩⟩⟩
    · exact (e _).symm_apply_eq.2 (Prod.ext (F.apply_zero t) (G.apply_zero t))
    · exact (e _).symm_apply_eq.2 (Prod.ext (F.apply_one t) (G.apply_one t))
    · exact (e _).symm_apply_eq.2 (Prod.ext (F.prop' s t ht) (G.prop' s t ht))
  · obtain ⟨n, hn, p, q, rfl, rfl⟩ := exists_ofLoop_pair x y
    let r : GenLoop (Fin n) (R.obj.X n) (R.obj.base n) :=
      ⟨⟨fun t => (e n).symm (p t, q t), (e n).symm.continuous.comp
        (p.1.continuous.prodMk q.1.continuous)⟩, fun t ht => (e n).symm_apply_eq.2 (Prod.ext
          ((p.2 t ht).trans (φ.hom.f_base n).symm) ((q.2 t ht).trans (ψ.hom.f_base n).symm))⟩
    have hr (t : Fin n → unitInterval) := (e n).apply_symm_apply (p t, q t)
    exact ⟨HomotopyRing.ofLoop rfl hn r, Prod.ext
      ((hφ hn r).trans (congrArg (HomotopyRing.ofLoop rfl hn) (GenLoop.ext _ _ fun t =>
        congrArg Prod.fst (hr t))))
      ((hψ hn r).trans (congrArg (HomotopyRing.ofLoop rfl hn) (GenLoop.ext _ _ fun t =>
        congrArg Prod.snd (hr t))))⟩

variable (A : CommutativeRingSpectrum) (K L : CompHaus.{0})

/-- Example: the cohomology ring of the empty space vanishes. -/
theorem subsingleton_cohomologyRing_empty :
    Subsingleton ((cohomologyRing.obj A).obj (op (.of PEmpty))) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨n, hn, p, q, rfl, rfl⟩ := HomotopyRing.exists_mk_pair x y
  exact congrArg (HomotopyRing.ofLoop rfl hn) (GenLoop.ext _ _ fun t =>
    MapSpace.ext fun k => k.elim)

/-- The cohomology ring of a disjoint sum is the product of those of the summands. -/
theorem bijective_cohomologyRing_sum :
    Function.Bijective fun x : (cohomologyRing.obj A).obj (op (.of (K ⊕ L))) =>
      ((cohomologyRing.obj A).map (CompHausLike.ofHom _ ⟨Sum.inl, continuous_inl⟩ :
          K ⟶ CompHaus.of (K ⊕ L)).op x,
        (cohomologyRing.obj A).map (CompHausLike.ofHom _ ⟨Sum.inr, continuous_inr⟩ :
          L ⟶ CompHaus.of (K ⊕ L)).op x) :=
  bijective_of_isHomeomorph _ _ fun n =>
    (FurtherNotions.FunctionRing.sumHomeomorph K L (A.obj.X n)).isHomeomorph

variable {K L} in
/-- Homotopic maps of spaces induce the same homomorphism of cohomology rings. -/
theorem cohomologyRing_map_eq_of_homotopic {f g : C(K, L)} (h : f.Homotopic g) :
    (cohomologyRing.obj A).map (CompHausLike.ofHom _ f).op =
      (cohomologyRing.obj A).map (CompHausLike.ofHom _ g).op := by
  obtain ⟨H⟩ := h
  ext x
  obtain ⟨⟨⟨n, hn⟩, p⟩, rfl⟩ := HomotopyRing.mk_surjective x
  refine (HomotopyRing.mapHom_mk _ _).trans (Eq.trans ?_ (HomotopyRing.mapHom_mk _ _).symm)
  refine HomotopyRing.mk_eq_mk_iff.2 (loopClass_eq_of_homotopic _ ?_)
  let q (t : Fin n → unitInterval) : MapSpace L (A.obj.X n) := p t
  refine ⟨⟨⟨⟨fun s => (q s.2).comp ⟨H.curry s.1, (H.curry s.1).continuous.continuousGeneratedBy⟩,
    MapSpace.continuous_iff.2 fun r => ?_⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact (MapSpace.continuous_iff.1 p.1.continuous (K := .of (unitInterval × _))
      (H.toContinuousMap.comp (.prodMap (.id _) r))).comp
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  · exact MapSpace.ext fun k => congrArg (q t) (H.apply_zero k)
  · exact MapSpace.ext fun k => congrArg (q t) (H.apply_one k)
  · exact MapSpace.ext fun k => (DFunLike.congr_fun (F := MapSpace L (A.obj.X n)) (p.2 t ht)
      (H (s, k))).trans (DFunLike.congr_fun (F := MapSpace L (A.obj.X n)) (p.2 t ht) (f k)).symm

/-- The value of a function on a point, as an isomorphism of commutative ring spectra. -/
noncomputable def commutativePointIso : (commutativeFunctionRing.obj A).obj (op (.of PUnit)) ≅ A :=
  ObjectProperty.isoMk _ (pointIso A.obj)

/-- The cohomology ring of a point is the homotopy ring of the spectrum. -/
noncomputable def pointEquiv : (cohomologyRing.obj A).obj (op (.of PUnit)) ≃+* homotopyRing.obj A :=
  (homotopyRing.mapIso (commutativePointIso A)).commRingCatIsoToRingEquiv

/-- The cohomology ring of a contractible space is that of a point. -/
theorem nonempty_ringEquiv_of_contractibleSpace [ContractibleSpace K] :
    Nonempty ((cohomologyRing.obj A).obj (op K) ≃+* homotopyRing.obj A) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit K
  let f : K ⟶ CompHaus.of PUnit := CompHausLike.ofHom _ e.toFun
  let g : CompHaus.of PUnit ⟶ K := CompHausLike.ofHom _ e.invFun
  have h₁ : (cohomologyRing.obj A).map (f ≫ g).op = (cohomologyRing.obj A).map (𝟙 K).op :=
    cohomologyRing_map_eq_of_homotopic A e.left_inv
  have h₂ : g ≫ f = 𝟙 _ := rfl
  let i : (cohomologyRing.obj A).obj (op K) ≅ (cohomologyRing.obj A).obj (op (.of PUnit)) :=
    { hom := (cohomologyRing.obj A).map g.op
      inv := (cohomologyRing.obj A).map f.op
      hom_inv_id := by
        rw [← Functor.map_comp, ← op_comp, h₁, op_id, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [← Functor.map_comp, ← op_comp, h₂, op_id, CategoryTheory.Functor.map_id] }
  exact ⟨i.commRingCatIsoToRingEquiv.trans (pointEquiv A)⟩

/-- Example: the zeroth cohomotopy ring of the unit interval is the ring of integers. -/
theorem nonempty_interval_ringEquiv_int :
    Nonempty ((cohomologyRing.obj sphereRing).obj (op (.of unitInterval)) ≃+* ℤ) := by
  obtain ⟨e⟩ := HomotopyRing.nonempty_sphere_ringEquiv_int
  have : ContractibleSpace (CompHaus.of unitInterval) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨e'⟩ := nonempty_ringEquiv_of_contractibleSpace sphereRing (.of unitInterval)
  exact ⟨e'.trans e⟩

/-- Example: the zeroth cohomotopy ring of a space with two points is `ℤ × ℤ`. -/
theorem nonempty_two_points_ringEquiv :
    Nonempty ((cohomologyRing.obj sphereRing).obj (op (.of (PUnit ⊕ PUnit))) ≃+* ℤ × ℤ) := by
  obtain ⟨e⟩ := HomotopyRing.nonempty_sphere_ringEquiv_int
  exact ⟨(RingEquiv.ofBijective (((cohomologyRing.obj sphereRing).map _).hom.prod
    ((cohomologyRing.obj sphereRing).map _).hom) (bijective_cohomologyRing_sum sphereRing
      (.of PUnit) (.of PUnit))).trans
        (((pointEquiv _).trans e).prodCongr ((pointEquiv _).trans e))⟩

end CohomologyRing

/-- Example: on the functions on the unit interval with values in the sphere spectrum, the values
at the two end points are different maps of ring spectra. -/
theorem value_zero_ne_value_one :
    (functionRing.obj sphereRing.obj).map (TopCat.ofHom (.const PUnit (0 : unitInterval))).op ≠
      (functionRing.obj sphereRing.obj).map
        (TopCat.ofHom (.const PUnit (1 : unitInterval))).op := by
  intro h
  let f : C(unitInterval, OnePoint (Fin 1 → ℝ)) :=
    ⟨fun t => ((fun _ => t.1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)),
      OnePoint.continuous_coe.comp (continuous_pi fun _ => continuous_subtype_val)⟩
  let f' : MapSpace unitInterval (OnePoint (Fin 1 → ℝ)) := ⟨f, f.continuous.continuousGeneratedBy⟩
  have h' : f 0 = f 1 := DFunLike.congr_fun (F := MapSpace PUnit (OnePoint (Fin 1 → ℝ)))
    (congrArg (fun φ : (functionRing.obj sphereRing.obj).obj (op (.of unitInterval)) ⟶ _ =>
      φ.f 1 f') h) PUnit.unit
  exact zero_ne_one (congrFun (OnePoint.coe_injective h') 0)

end FunctionRing

end FurtherTheory
