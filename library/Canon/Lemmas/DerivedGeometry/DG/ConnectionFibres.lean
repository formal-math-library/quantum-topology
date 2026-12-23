import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DG.ConnectionLifts
import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DG.TupleProjection
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The tuples of connections of one length

The tuples of connections with `n` positions and the maps over the identity are the power of the
category of modules with connection, and the projection of a tuple to one position is strongly
coCartesian over `ρ^a`.

## Main definitions and results

* `DerivedGeometry.ConnectionTuples.tupleFunctor δ n`, an equivalence onto the fibre.
* `DerivedGeometry.ConnectionTuples.memberProjection`, strongly coCartesian.
* `DerivedGeometry.ConnectionTuples.isQuasiIso_tupleMap_iff`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R} {n : ℕ}

variable (δ) in
/-- The tuple of a family of modules with connection. -/
abbrev tupleOf (M : Fin n → ConnectionModule δ) : ConnectionTuples δ :=
  ⟨FinPtd.of n, M⟩

/-- A family of maps of modules with connection, as a map of tuples. -/
def tupleMap {M N : Fin n → ConnectionModule δ} (f : M ⟶ N) : tupleOf δ M ⟶ tupleOf δ N :=
  homMk (X := tupleOf δ M) (Y := tupleOf δ N) (𝟙 (FinPtd.of.{u} n)) (fun a => MultilinearMap.ofSemilinear (𝟙 R.obj)
      (fun b => (M b).toSemifree.toDGModule) a (ModuleTuple.fibre_id a) (N a).toSemifree.toDGModule
      (f a).toLinearMap.toAddMonoidHom (f a).map_mem (fun r u => (f a).toLinearMap.map_smul r u)
      (f a).map_d)
    fun a x => by
      change (N a).del ((f a).toLinearMap (x a).val) =
        ∑ b ∈ fibre (𝟙 (FinPtd.of.{u} n) : FinPtd.of.{u} n ⟶ FinPtd.of n) a,
          (f a).toLinearMap (DGModule.slot (M := fun b => (M b).toSemifree.toDGModule) x b
            ((M b).derive (x b)) a).val
      rw [ModuleTuple.fibre_id, Finset.sum_singleton]
      refine ((f a).map_del _).symm.trans (congrArg (f a).toLinearMap ?_)
      simp [ConnectionModule.derive]

theorem tupleMap_id (M : Fin n → ConnectionModule δ) : tupleMap (𝟙 M) = 𝟙 (tupleOf δ M) :=
  Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))

theorem tupleMap_comp {L M N : Fin n → ConnectionModule δ} (f : L ⟶ M) (g : M ⟶ N) :
    tupleMap (f ≫ g) = tupleMap f ≫ tupleMap g :=
  Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm
    fun j x => by
      change (g j).toLinearMap ((f j).toLinearMap (x j).val) =
        ((crossing (fun a : Fin n => some a) (fibre (fun a : Fin n => some a) j)
          fun a => (x a).degree).negOnePow : ℤ) • (g j).toLinearMap ((f j).toLinearMap (x j).val)
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      rintro a - b - ⟨hab, i, i', hi, hi', h⟩
      obtain rfl : a = i := Option.some_injective _ hi
      obtain rfl : b = i' := Option.some_injective _ hi'
      exact lt_asymm hab h))

/-- Every map of tuples of one length over the identity is a family of maps of modules. -/
theorem exists_eq_tupleMap {M N : Fin n → ConnectionModule δ} (F : tupleOf δ M ⟶ tupleOf δ N)
    (hF : F.1.1.indexHom = 𝟙 (FinPtd.of.{u} n)) : ∃ f : M ⟶ N, F = tupleMap f := by
  classical
  obtain ⟨α, G, hG, rfl⟩ := exists_eq_homMk F
  obtain rfl : α = 𝟙 (FinPtd.of.{u} n) := hF
  have key : ∀ a : Fin n, ∃ g : M a ⟶ N a, ∀ x, (G a).toFun x = g.toLinearMap (x a).val := by
    intro a
    obtain ⟨g, hmem, hsmul, hd, hg⟩ :=
      (G a).exists_eq_ofSemilinear (ModuleTuple.fibre_id (n := FinPtd.of.{u} n) a)
    have hval : ∀ x, (G a).toFun x = g (x a).val := fun x =>
      congrArg (fun K => K.toFun x) hg
    refine ⟨⟨{ toFun := g, map_add' := map_add g, map_smul' := hsmul }, hmem, hd, fun u => ?_⟩,
      hval⟩
    change g ((M a).del u) = (N a).del (g u)
    induction u using (M a).toSemifree.toDGModule.induction_deg with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | homog m u hu =>
      let x : ∀ b, ((M b).toSemifree.toDGModule).Homog :=
        DGModule.slot (fun b => (M b).toSemifree.toDGModule.zeroHomog) a ⟨m, u, hu⟩
      have h := hG a x
      simp only [hval] at h
      change (N a).del (g (x a).val) =
        ∑ b ∈ fibre (𝟙 (FinPtd.of.{u} n) : FinPtd.of.{u} n ⟶ FinPtd.of n) a,
          g (DGModule.slot (M := fun b => (M b).toSemifree.toDGModule) x b
            ((M b).derive (x b)) a).val at h
      rw [ModuleTuple.fibre_id, Finset.sum_singleton, DGModule.slot, Function.update_self,
        show x a = ⟨m, u, hu⟩ from Function.update_self _ _ _] at h
      exact h.symm
  choose g hg using key
  exact ⟨g, Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun a x => hg a x))⟩

/-- The maps of tuples determine the maps of modules. -/
theorem tupleMap_injective {M N : Fin n → ConnectionModule δ} :
    Function.Injective (tupleMap (M := M) (N := N)) := fun f g h => funext fun a => by
  classical
  refine ConnectionModule.Hom.ext (LinearMap.ext fun u => ?_)
  induction u using (M a).toSemifree.toDGModule.induction_deg with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | homog m u hu =>
    let x : ∀ b, ((M b).toSemifree.toDGModule).Homog :=
      DGModule.slot (fun b => (M b).toSemifree.toDGModule.zeroHomog) a ⟨m, u, hu⟩
    have h' : (f a).toLinearMap (x a).val = (g a).toLinearMap (x a).val :=
      congrArg (fun K : tupleOf δ M ⟶ tupleOf δ N => (K.1.1.maps a).toFun x) h
    rwa [show x a = ⟨m, u, hu⟩ from Function.update_self _ _ _] at h'

variable (δ n) in
/-- Families of modules with connection, as the tuples of one length. -/
def tupleFunctor :
    (Fin n → ConnectionModule δ) ⥤ (positions δ).Fiber (FinPtd.of.{u + 1} n) where
  obj M := ⟨tupleOf δ M, rfl⟩
  map f := ⟨tupleMap f, IsHomLift.map (positions δ) (tupleMap f)⟩
  map_id M := Subtype.ext (tupleMap_id M)
  map_comp f g := Subtype.ext (tupleMap_comp f g)

instance : (tupleFunctor δ n).Faithful where
  map_injective h := tupleMap_injective (congrArg Subtype.val h)

instance : (tupleFunctor δ n).Full where
  map_surjective {M N} F := by
    have h : F.1.1.1.indexHom = 𝟙 (FinPtd.of.{u} n) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions δ) (tupleOf δ M) (tupleOf δ N)
        (𝟙 (FinPtd.of.{u + 1} n)) F.1 F.2).symm
    obtain ⟨f, hf⟩ := exists_eq_tupleMap F.1 h
    exact ⟨f, Subtype.ext hf.symm⟩

instance : (tupleFunctor δ n).EssSurj where
  mem_essImage := by
    rintro ⟨⟨⟨m⟩, M⟩, h⟩
    obtain rfl : m = n := congrArg ULift.down h
    exact ⟨M, ⟨Iso.refl _⟩⟩

instance : (tupleFunctor δ n).IsEquivalence where

/-- A family of maps is a quasi-isomorphism of tuples exactly when each member is one. -/
theorem isQuasiIso_tupleMap_iff {M N : Fin n → ConnectionModule δ} (f : M ⟶ N) :
    ModuleTuple.IsQuasiIso (tupleMap f).1.1 ↔
      ∀ a, ModuleTuple.IsQuasiIso ((ConnectionModule.single δ).map (f a)).1.1 := by
  have hval : ∀ (a : Fin n) (m : ℤ) (x : (M a).toSemifree.toDGModule.carrier)
      (hx : x ∈ (M a).toSemifree.toDGModule.deg m),
      ((tupleMap f).1.1.maps a).single a m x hx =
        (((ConnectionModule.single δ).map (f a)).1.1.maps (0 : Fin 1)).single (0 : Fin 1) m x hx :=
    fun a m x hx => by
      change (f a).toLinearMap (DGModule.slot (M := fun b => (M b).toSemifree.toDGModule)
          (fun b => (M b).toSemifree.toDGModule.zeroHomog) a ⟨m, x, hx⟩ a).val =
        (f a).toLinearMap (DGModule.slot (M := fun _ : Fin 1 => (M a).toSemifree.toDGModule)
          (fun _ => (M a).toSemifree.toDGModule.zeroHomog) (0 : Fin 1) ⟨m, x, hx⟩ 0).val
      simp [DGModule.slot]
  have hiff : ∀ a, MultilinearMap.IsQuasiIsoAt ((tupleMap f).1.1.maps a) a ↔
      MultilinearMap.IsQuasiIsoAt (((ConnectionModule.single δ).map (f a)).1.1.maps (0 : Fin 1))
        (0 : Fin 1) := fun a => by
    refine forall_congr' fun m => and_congr (forall₂_congr fun y _ => exists₂_congr fun x hx => ?_)
      (forall₂_congr fun x hx => ?_)
    · exact iff_of_eq (congrArg (fun v => v - y ∈ (N a).toSemifree.toDGModule.boundaries m)
        (hval a m x hx.1))
    · exact iff_of_eq (congrArg (fun v => v ∈ (N a).toSemifree.toDGModule.boundaries m →
        x ∈ (M a).toSemifree.toDGModule.boundaries m) (hval a m x hx.1))
  refine ⟨fun h a => ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} 1))), fun b j hb => ?_⟩,
    fun h => ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} n))), fun b j hb => ?_⟩⟩
  · obtain rfl : b = j := Option.some_injective _ hb
    obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    exact (hiff a).1 (h.2 a a rfl)
  · obtain rfl : b = j := Option.some_injective _ hb
    exact (hiff b).2 ((h b).2 (0 : Fin 1) (0 : Fin 1) rfl)

/-! ### The projections to the members -/

variable (M : Fin n → ConnectionModule δ) (a : Fin n)

/-- The projection of a tuple to its member at a position. -/
def memberProjection : tupleOf δ M ⟶ tupleOf δ fun _ : Fin 1 => M a :=
  homMk (X := tupleOf δ M) (Y := tupleOf δ fun _ : Fin 1 => M a) (FinPtd.rho.{u} n a)
    (fun j => MultilinearMap.proj (fun b => (M b).toSemifree.toDGModule) a _ (fibre_rho.{u} n a j))
    fun j x => by
      change (M a).del (x a).val = ∑ b ∈ fibre (FinPtd.rho.{u} n a) j,
        (DGModule.slot (M := fun b => (M b).toSemifree.toDGModule) x b ((M b).derive (x b)) a).val
      rw [fibre_rho, Finset.sum_singleton]
      simp [DGModule.slot, ConnectionModule.derive]

theorem crossing_fibre_rho {m : ℕ} (γ : Fin n → Option (Fin m)) (j : Fin 1) (d : Fin n → ℤ) :
    crossing γ (fibre (FinPtd.rho.{u} n a) j) d = 0 := by
  refine crossing_eq_zero _ ?_
  rintro b hb c hc ⟨hbc, -⟩
  rw [fibre_rho, Finset.mem_singleton] at hb hc
  subst hb hc
  exact lt_irrefl _ hbc

theorem memberProjection_natural {M N : Fin n → ConnectionModule δ} (f : M ⟶ N) (a : Fin n) :
    tupleMap f ≫ memberProjection N a =
      memberProjection M a ≫ tupleMap (fun _ : Fin 1 => f a) :=
  Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => by
      change ((crossing (fun b : Fin n => some b)
          (fibre (𝟙 (FinPtd.of.{u} n) ≫ FinPtd.rho.{u} n a : FinPtd.of.{u} n ⟶ FinPtd.of 1) j)
          fun b => (x b).degree).negOnePow : ℤ) • (f a).toLinearMap (x a).val =
        ((crossing (FinPtd.rho.{u} n a)
          (fibre (FinPtd.rho.{u} n a ≫ 𝟙 (FinPtd.of.{u} 1) : FinPtd.of.{u} n ⟶ FinPtd.of 1) j)
          fun b => (x b).degree).negOnePow : ℤ) • (f a).toLinearMap (x a).val
      rw [Category.id_comp, Category.comp_id]
      exact congrArg (fun z : ℤ => (z.negOnePow : ℤ) • (f a).toLinearMap (x a).val)
        ((crossing_fibre_rho a _ j _).trans (crossing_fibre_rho a _ j _).symm)))

/-- The projection to a member is strongly coCartesian. -/
theorem isStronglyCocartesian_memberProjection :
    (positions δ).IsStronglyCocartesian
      (show (positions δ).obj (tupleOf δ M) ⟶ FinPtd.of.{u + 1} 1 from FinPtd.rho.{u} n a)
      (memberProjection M a) := by
  classical
  let P := tupleOf δ fun _ : Fin 1 => M a
  let α : (tupleOf δ M).index ⟶ FinPtd.of.{u} 1 := FinPtd.rho.{u} n a
  let T := tensorTuple (tupleOf δ M) α
  obtain ⟨χ, ⟨hχ, hχc⟩, -⟩ :=
    existsUnique_toTensor_comp (tupleOf δ M) α (Z := P) (𝟙 (FinPtd.of.{u} 1))
      (memberProjection M a) (Category.comp_id _).symm
  let S := fibre (FinPtd.rho.{u} n a) (0 : Fin 1)
  obtain ⟨g, hmem, hsmul, hd, hg⟩ :=
    (connectionTensorMap M S).exists_eq_ofSemilinear (fibre_rho.{u} n a 0)
  have hval : ∀ x, (connectionTensorMap M S).toFun x = g (x a).val :=
    fun x => congrArg (fun K => K.toFun x) hg
  have hdel : ∀ u, g ((M a).del u) = tensorDel M S (g u) := fun u => by
    induction u using (M a).toSemifree.toDGModule.induction_deg with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | homog m u hu =>
      let x : ∀ b, ((M b).toSemifree.toDGModule).Homog :=
        DGModule.slot (fun b => (M b).toSemifree.toDGModule.zeroHomog) a ⟨m, u, hu⟩
      have h := tensorDel_universal M S x
      simp only [hval] at h
      rw [Finset.sum_congr (fibre_rho.{u} n a 0) (fun _ _ => rfl), Finset.sum_singleton,
        DGModule.slot, Function.update_self,
        show x a = ⟨m, u, hu⟩ from Function.update_self _ _ _] at h
      exact h.symm
  let g₀ : M a ⟶ T.obj (0 : Fin 1) :=
    ⟨{ toFun := g, map_add' := map_add g, map_smul' := hsmul }, hmem, hd, hdel⟩
  let ψ : P ⟶ T := tupleMap fun j : Fin 1 => (Fin.fin_one_eq_zero j).symm ▸ g₀
  have hψ : memberProjection M a ≫ ψ = toTensor (tupleOf δ M) α :=
    Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _) (Category.comp_id _)
      fun j x => by
        obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
        refine Eq.trans ?_ (hval x).symm
        change ((crossing (FinPtd.rho.{u} n a) (fibre (FinPtd.rho.{u} n a ≫ 𝟙 (FinPtd.of.{u} 1) :
          FinPtd.of.{u} n ⟶ FinPtd.of 1) (0 : Fin 1))
            fun b => (x b).degree).negOnePow : ℤ) • g (x a).val = g (x a).val
        rw [Category.comp_id]
        rw [crossing_fibre_rho a (FinPtd.rho.{u} n a), Int.negOnePow_zero, Units.val_one, one_smul]))
  have h₁ : χ ≫ ψ = 𝟙 T := by
    obtain ⟨χ₀, -, huniq⟩ := existsUnique_toTensor_comp (tupleOf δ M) α (Z := T)
      (𝟙 (FinPtd.of.{u} 1)) (toTensor (tupleOf δ M) α) (Category.comp_id _).symm
    refine (huniq (χ ≫ ψ) ⟨?_, by rw [← Category.assoc, hχc, hψ]⟩).trans
      (huniq (𝟙 T) ⟨rfl, Category.comp_id _⟩).symm
    change χ.1.1.indexHom ≫ 𝟙 (FinPtd.of.{u} 1) = 𝟙 _
    rw [hχ]
    exact Category.comp_id (𝟙 (FinPtd.of.{u} 1))
  have h₂ : ψ ≫ χ = 𝟙 P := by
    have hi : (ψ ≫ χ).1.1.indexHom = 𝟙 (FinPtd.of.{u} 1) := by
      change 𝟙 (FinPtd.of.{u} 1) ≫ χ.1.1.indexHom = _
      rw [hχ]
      exact Category.id_comp (𝟙 (FinPtd.of.{u} 1))
    obtain ⟨e, he⟩ := exists_eq_tupleMap (ψ ≫ χ) hi
    rw [he, ← tupleMap_id]
    refine congrArg tupleMap (funext fun j => ?_)
    obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
    refine ConnectionModule.Hom.ext (LinearMap.ext fun u => ?_)
    induction u using (M a).toSemifree.toDGModule.induction_deg with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | homog m u hu =>
      have h : memberProjection M a ≫ tupleMap e = memberProjection M a := by
        rw [← he, ← Category.assoc, hψ, hχc]
      let x : ∀ b, ((M b).toSemifree.toDGModule).Homog :=
        DGModule.slot (fun b => (M b).toSemifree.toDGModule.zeroHomog) a ⟨m, u, hu⟩
      have h' : regroupValue (memberProjection M a).1.1.maps ((tupleMap e).1.1.maps (0 : Fin 1)).toFun
          (fibre (FinPtd.rho.{u} n a ≫ 𝟙 (FinPtd.of.{u} 1) : FinPtd.of.{u} n ⟶ FinPtd.of 1) 0) x =
            (x a).val :=
        congrArg (fun K : tupleOf δ M ⟶ P => (K.1.1.maps (0 : Fin 1)).toFun x) h
      change ((crossing (FinPtd.rho.{u} n a) (fibre (FinPtd.rho.{u} n a ≫ 𝟙 (FinPtd.of.{u} 1) :
          FinPtd.of.{u} n ⟶ FinPtd.of 1) (0 : Fin 1))
        fun b => (x b).degree).negOnePow : ℤ) • (e 0).toLinearMap (x a).val = (x a).val at h'
      rw [Category.comp_id] at h'
      rw [crossing_fibre_rho a (FinPtd.rho.{u} n a), Int.negOnePow_zero, Units.val_one, one_smul] at h'
      rw [show x a = ⟨m, u, hu⟩ from Function.update_self _ _ _] at h'
      exact h'
  have hc := isStronglyCocartesian_toTensor (tupleOf δ M) α
  let i : T ≅ P := ⟨χ, ψ, h₁, h₂⟩
  have : (positions δ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom := by
    rw [show 𝟙 (FinPtd.of.{u + 1} 1) = (positions δ).map χ from hχ.symm]
    exact IsHomLift.map (positions δ) χ
  have : (positions δ).IsStronglyCocartesian
      ((show (positions δ).obj (tupleOf δ M) ⟶ FinPtd.of.{u + 1} 1 from FinPtd.rho.{u} n a) ≫
        𝟙 _) (toTensor (tupleOf δ M) α ≫ i.hom) := by
    have : (positions δ).IsStronglyCocartesian (𝟙 (FinPtd.of.{u + 1} 1)) i.hom :=
      @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ (positions δ) _ _ _ _ _ _
        (inferInstanceAs ((positions δ).IsHomLift (𝟙 _) i.hom)) i.isIso_hom
    infer_instance
  rw [Category.comp_id] at this
  rwa [hχc] at this

end DerivedGeometry.ConnectionTuples
