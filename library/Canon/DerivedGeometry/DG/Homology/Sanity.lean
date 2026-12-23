import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DGHom.AdjoinOdd

/-!
# Checks of homology and quasi-isomorphisms of dg modules

The ground ring has homology `k` in degree zero and none in other degrees; with an odd
`e`, `de = 1`, adjoined it has none at all.  Identities are quasi-isomorphisms, the zero
endomorphism is one for the acyclic module and not for the ground ring, and a map that forgets a
position is none.

A map of tuples `(A, M₁, …, Mₘ) ⟶ (B, N₁, …, Nₘ)` along a permutation of the positions is a
quasi-isomorphism exactly when its maps `Mᵢ → Nⱼ` are bijective on all homology groups
(`isQuasiIso_permHom_iff`, `exists_permHom_eq`).  The map of the two-term complex of an element `f`
that is no zero divisor to the quotient by `f` is one (`isQuasiIso_augmentation`).  For a map of
algebras as a map of modules the notion is the one of dg algebras (`isQuasiIso_ofAlgebras_iff`).
-/

namespace DerivedGeometry.HomologySanity

universe u v

open CategoryTheory InfinityCat

variable (k : Type u) [CommRing k]

/-- The ground ring has no boundaries. -/
theorem ground_boundaries (n : ℤ) : (DGModule.self (groundAlgebra k).obj).boundaries n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := hx
  rfl

/-- The ground ring has no homology outside degree zero. -/
theorem ground_homologyVanishes {n : ℤ} (hn : n ≠ 0) :
    (DGModule.self (groundAlgebra k).obj).HomologyVanishes n := fun x hx => by
  rw [eq_zero_of_mem_groundDeg k hn (show x ∈ groundDeg k n from hx.1)]
  exact zero_mem _

/-- The homology of a nonzero ground ring in degree zero does not vanish. -/
theorem not_ground_homologyVanishes [Nontrivial k] :
    ¬ (DGModule.self (groundAlgebra k).obj).HomologyVanishes 0 := fun h => by
  have h1 : (1 : k) ∈ (DGModule.self (groundAlgebra k).obj).boundaries 0 :=
    h ⟨show (1 : k) ∈ groundDeg k 0 by simp [groundDeg], rfl⟩
  rw [ground_boundaries k] at h1
  exact one_ne_zero (α := k) h1

/-- The homology of the ground ring in degree zero is the ring. -/
theorem ground_homology_zero_bijective : Function.Bijective fun x : k =>
    ((⟨x, ⟨show x ∈ groundDeg k 0 by simp [groundDeg], rfl⟩⟩ :
      (DGModule.self (groundAlgebra k).obj).cycles 0) :
        (DGModule.self (groundAlgebra k).obj).homology 0) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' := (QuotientAddGroup.eq.1 h : _)
    rw [AddSubgroup.mem_addSubgroupOf, ground_boundaries k, AddSubgroup.mem_bot] at h'
    exact neg_add_eq_zero.1 h'
  · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨x, rfl⟩

/-- The ground ring with an odd `e` adjoined, `de = 1`. -/
noncomputable abbrev acyclic : CommDGAlgCat.{u} k :=
  adjoinOdd (groundAlgebra k) (1 : k) (show (1 : k) ∈ groundDeg k 0 by simp [groundDeg]) rfl

/-- The inclusion of the ground ring in the acyclic algebra. -/
noncomputable abbrev toAcyclic : groundAlgebra k ⟶ acyclic k :=
  adjoinOddIncl (groundAlgebra k) (1 : k) (show (1 : k) ∈ groundDeg k 0 by simp [groundDeg]) rfl

/-- The acyclic algebra has vanishing homology in every degree. -/
theorem acyclic_homologyVanishes (n : ℤ) :
    (DGModule.self (acyclic k).obj).HomologyVanishes n := by
  rintro x ⟨⟨hx, -⟩, hd⟩
  have hb : OddExtension.snd x = (0 : k) := by
    have h : (0 : k) + 1 * OddExtension.snd x = 0 := congrArg OddExtension.fst hd
    simpa using h
  refine ⟨OddExtension.mk' (R := (groundAlgebra k).obj) (0 : k) (OddExtension.fst x),
    ⟨zero_mem _, by simpa using hx⟩, OddExtension.ext ?_ ?_⟩
  · show (0 : k) + 1 * OddExtension.fst x = OddExtension.fst x
    simp
  · show -(0 : k) = OddExtension.snd x
    simp [hb]

/-- A homology group is zero exactly when it vanishes in the sense used for the heart. -/
theorem subsingleton_homology_iff {R : Type v} [CommRing R] {A : DGAlgCat.{u} R} (M : DGModule A)
    (n : ℤ) : Subsingleton (M.homology n) ↔ M.HomologyVanishes n := by
  rw [QuotientAddGroup.subsingleton_iff, AddSubgroup.addSubgroupOf_eq_top]
  rfl

/-- So the homology groups of the acyclic algebra have one element. -/
theorem acyclic_subsingleton_homology (n : ℤ) :
    Subsingleton ((DGModule.self (acyclic k).obj).homology n) :=
  (subsingleton_homology_iff _ n).2 (acyclic_homologyVanishes k n)

section ZeroHomology

variable {R : Type u} [CommRing R] (A : CommDGAlgCat.{v} R)

/-- `H₀(A)` as a ring kills exactly the cycles that are boundaries of the algebra as a module. -/
theorem toZeroHomology_eq_zero_iff (x : CommDGAlgCat.zeroCycles A) :
    CommDGAlgCat.toZeroHomology A x = 0 ↔ x.1 ∈ (DGModule.self A.obj).boundaries 0 :=
  Ideal.Quotient.eq_zero_iff_mem.trans
    ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩

/-- Every class in `H₀(A)` has a cycle. -/
theorem toZeroHomology_surjective : Function.Surjective (CommDGAlgCat.toZeroHomology A) :=
  Ideal.Quotient.mk_surjective

/-- `H₀(A)` is the homology of `A` as a module over itself: the same cycles have the same class. -/
theorem toZeroHomology_eq_iff (x y : CommDGAlgCat.zeroCycles A) :
    CommDGAlgCat.toZeroHomology A x = CommDGAlgCat.toZeroHomology A y ↔
      ((⟨x.1, x.2⟩ : (DGModule.self A.obj).cycles 0) : (DGModule.self A.obj).homology 0) =
        (⟨y.1, y.2⟩ : (DGModule.self A.obj).cycles 0) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, toZeroHomology_eq_zero_iff, sub_eq_neg_add]
  exact (QuotientAddGroup.eq (s := ((DGModule.self A.obj).boundaries 0).addSubgroupOf
    ((DGModule.self A.obj).cycles 0)) (a := ⟨x.1, x.2⟩) (b := ⟨y.1, y.2⟩)).symm

end ZeroHomology

/-- `H₀` of the ground ring is the ground ring. -/
theorem ground_zeroHomology_bijective :
    Function.Bijective (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun z => ?_⟩
  · rw [← AlgHom.commutes (CommDGAlgCat.toZeroHomology (groundAlgebra k)),
      toZeroHomology_eq_zero_iff, ground_boundaries k] at hc
    exact hc
  · obtain ⟨x, rfl⟩ := toZeroHomology_surjective _ z
    exact ⟨x.1, (AlgHom.commutes (CommDGAlgCat.toZeroHomology (groundAlgebra k)) _).symm.trans
      (congrArg _ (Subtype.ext rfl))⟩

/-- `H₀` of the acyclic algebra is the zero ring. -/
theorem acyclic_zeroHomology_subsingleton :
    Subsingleton (CommDGAlgCat.zeroHomology (acyclic k)) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨x, rfl⟩ := toZeroHomology_surjective _ z
  exact (toZeroHomology_eq_zero_iff _ _).2 (acyclic_homologyVanishes k 0 ⟨x.2.1, x.2.2⟩)

section QuasiIso

variable {R : Type u} [CommRing R]

/-- The identity is a quasi-isomorphism. -/
theorem isQuasiIso_id (X : ModuleTuple.{v} R) : ModuleTuple.IsQuasiIso (𝟙 X) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 X.index)), fun a j h n => ?_⟩
  obtain rfl : a = j := Option.some_injective _ h
  have hs : ∀ (x : (X.obj a).carrier) (hx : x ∈ (X.obj a).deg n),
      MultilinearMap.single ((𝟙 X : X ⟶ X).maps a) a n x hx = x := fun x hx => by
    show (DGModule.slot _ a ⟨n, x, hx⟩ a).val = x
    simp
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx hx' => ?_⟩
  · rw [hs, sub_self]
    exact zero_mem _
  · rwa [hs] at hx'

/-- The zero multilinear map. -/
def zeroMap {A B : DGAlgCat.{v} R} (φ : A ⟶ B) {p : ℕ} (M : Fin p → DGModule A)
    (S : Finset (Fin p)) (N : DGModule B) : MultilinearMap φ M S N where
  toFun _ := 0
  mem' _ := zero_mem _
  congr' _ := rfl
  map_add' _ _ _ _ _ _ _ := (add_zero _).symm
  map_smul' _ _ _ _ _ := by simp
  d_apply' _ := by simp

/-- The algebra as the only module of a tuple of `m` positions. -/
noncomputable abbrev selfTuple (A : CommDGAlgCat.{v} R) (m : ℕ) : ModuleTuple.{v} R :=
  ⟨A, FinPtd.of m, fun _ => DGModule.self A.obj⟩

/-- The map of tuples along `α` that is zero at every position. -/
noncomputable def zeroHom (A : CommDGAlgCat.{v} R) {m n : ℕ}
    (α : (FinPtd.of m : FinPtd.{v}) ⟶ FinPtd.of n) : selfTuple A m ⟶ selfTuple A n :=
  ⟨𝟙 A, α, fun _ => zeroMap _ _ _ _⟩

end QuasiIso

/-- The zero endomorphism of a nonzero ground ring is not a quasi-isomorphism. -/
theorem not_isQuasiIso_zero [Nontrivial k] :
    ¬ ModuleTuple.IsQuasiIso (zeroHom (groundAlgebra k) (𝟙 (FinPtd.of 1 : FinPtd.{u}))) := fun h =>
  not_ground_homologyVanishes k fun y hy => by
    obtain ⟨x, hx, e⟩ := (h.2 0 0 rfl 0).1 y hy
    have h0 := neg_mem e
    rw [neg_sub] at h0
    exact (congrArg (· ∈ (DGModule.self (groundAlgebra k).obj).boundaries 0) (sub_zero y)).mp h0

/-- For the acyclic algebra the zero endomorphism is a quasi-isomorphism: only the maps on
homology count. -/
theorem isQuasiIso_zero_acyclic :
    ModuleTuple.IsQuasiIso (zeroHom (acyclic k) (𝟙 (FinPtd.of 1 : FinPtd.{u}))) :=
  ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))), fun _ _ _ n =>
    ⟨fun _ hy => ⟨0, zero_mem _, acyclic_homologyVanishes k n (sub_mem (zero_mem _) hy)⟩,
      fun _ hx _ => acyclic_homologyVanishes k n hx⟩⟩

/-- A map onto an acyclic module from one with homology is no quasi-isomorphism: it is not
injective on homology, though every class of the target comes from one of the source. -/
theorem not_isQuasiIso_toAcyclic [Nontrivial k] :
    ¬ ModuleTuple.IsQuasiIso (X := selfTuple (groundAlgebra k) 1) (Y := selfTuple (acyclic k) 1)
      ⟨toAcyclic k, 𝟙 _, fun _ => zeroMap _ _ _ _⟩ := fun h =>
  not_ground_homologyVanishes k fun y hy => (h.2 0 0 rfl 0).2 y hy (zero_mem _)

/-- The zero map of tuples along maps of the algebras and of the positions. -/
def zeroAlong {R : Type u} [CommRing R] {X Y : ModuleTuple.{v} R} (φ : X.alg ⟶ Y.alg)
    (α : X.index ⟶ Y.index) : X ⟶ Y :=
  ⟨φ, α, fun _ => zeroMap _ _ _ _⟩

/-- The acyclic algebra as the only module of a tuple over the ground ring. -/
noncomputable abbrev acyclicTuple : ModuleTuple.{u} k :=
  ⟨groundAlgebra k, FinPtd.of 1,
    fun _ => DGModule.restrictScalars (toAcyclic k).hom (DGModule.self (acyclic k).obj)⟩

/-- A map from an acyclic module to one with homology is no quasi-isomorphism: it is injective on
homology, and no class of the target but zero comes from the source. -/
theorem not_isQuasiIso_fromAcyclic [Nontrivial k] : ¬ ModuleTuple.IsQuasiIso
    (zeroAlong (𝟙 _) (𝟙 _) : acyclicTuple k ⟶ selfTuple (groundAlgebra k) 1) := fun h =>
  not_ground_homologyVanishes k fun y hy => by
    obtain ⟨x, hx, e⟩ := (h.2 0 0 rfl 0).1 y hy
    have h0 := neg_mem e
    rw [neg_sub] at h0
    exact (congrArg (· ∈ (DGModule.self (groundAlgebra k).obj).boundaries 0) (sub_zero y)).mp h0

/-- Forgetting one of two acyclic modules is no quasi-isomorphism of tuples. -/
theorem not_isQuasiIso_forget :
    ¬ ModuleTuple.IsQuasiIso (zeroHom (acyclic k)
      (fun a : Fin 2 => if a = 0 then some (0 : Fin 1) else none :
        (FinPtd.of 2 : FinPtd.{u}) ⟶ FinPtd.of 1)) := by
  rintro ⟨⟨g, hg, -⟩, -⟩
  have h := congrFun hg 1
  simp [CategoryStruct.comp, CategoryStruct.id, zeroHom] at h

section Semilinear

variable {R : Type u} [CommRing R] {A B : CommDGAlgCat.{v} R}

/-- A map of chain complexes between dg modules that is semilinear along a map of algebras. -/
structure SemilinearMap (φ : A ⟶ B) (M : DGModule A.obj) (N : DGModule B.obj) where
  /-- The map. -/
  map : M.carrier →+ N.carrier
  mem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → map x ∈ N.deg n
  smul : ∀ (r : A.obj.carrier) (x : M.carrier), map (r • x) = φ.hom.toAlgHom r • map x
  d : ∀ x, map (M.d x) = N.d (map x)

variable {φ : A ⟶ B} {M : DGModule A.obj} {N : DGModule B.obj}

/-- The identity of a module. -/
def SemilinearMap.id (M : DGModule A.obj) : SemilinearMap (𝟙 A) M M where
  map := AddMonoidHom.id M.carrier
  mem h := h
  smul _ _ := rfl
  d _ := rfl

/-- A permutation takes exactly one position to each position. -/
theorem fibre_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    Koszul.fibre (fun b => some (σ.symm b)) a = {σ a} := by
  ext b
  rw [Koszul.mem_fibre, Finset.mem_singleton, Option.some_inj, σ.symm_apply_eq]

/-- Semilinear maps from `M (σ a)` to `N a` for a permutation `σ`, as a map of tuples. -/
noncomputable def SemilinearMap.permHom {m : ℕ} {M : Fin m → DGModule A.obj}
    {N : Fin m → DGModule B.obj} (σ : Equiv.Perm (Fin m))
    (f : ∀ a, SemilinearMap φ (M (σ a)) (N a)) :
    (⟨A, FinPtd.of m, M⟩ : ModuleTuple.{v} R) ⟶ ⟨B, FinPtd.of m, N⟩ :=
  ⟨φ, fun a => some (σ.symm a), fun a => MultilinearMap.ofSemilinear φ.hom _ (σ a)
    (fibre_perm σ a) (N a) (f a).map (f a).mem (f a).smul (f a).d⟩

/-- Semilinear maps, one for each position, as a map of tuples with the identity on positions. -/
noncomputable abbrev SemilinearMap.tupleHom {m : ℕ} {M : Fin m → DGModule A.obj}
    {N : Fin m → DGModule B.obj} (f : ∀ a, SemilinearMap φ (M a) (N a)) :
    (⟨A, FinPtd.of m, M⟩ : ModuleTuple.{v} R) ⟶ ⟨B, FinPtd.of m, N⟩ :=
  permHom (Equiv.refl _) f

/-- A semilinear map, as a map of tuples with one module. -/
noncomputable abbrev SemilinearMap.hom (f : SemilinearMap φ M N) :
    (⟨A, FinPtd.of 1, fun _ => M⟩ : ModuleTuple.{v} R) ⟶ ⟨B, FinPtd.of 1, fun _ => N⟩ :=
  tupleHom fun _ => f

/-- The map of homology groups. -/
noncomputable def SemilinearMap.onHomology (f : SemilinearMap φ M N) (n : ℤ) :
    M.homology n →+ N.homology n :=
  QuotientAddGroup.map _ _
    ((f.map.comp (M.cycles n).subtype).codRestrict (N.cycles n) fun x =>
      ⟨f.mem x.2.1, (f.d x.1).symm.trans ((congrArg f.map x.2.2).trans (map_zero _))⟩)
    fun _ ⟨y, hy, e⟩ => ⟨f.map y, f.mem hy, (f.d y).symm.trans (congrArg f.map e)⟩

/-- A semilinear map is bijective on the homology in degree `n` exactly when every cycle of the
target is homologous to the image of a cycle and every cycle with a boundary as image is a
boundary. -/
theorem SemilinearMap.bijective_onHomology_iff (f : SemilinearMap φ M N) (n : ℤ) :
    Function.Bijective (f.onHomology n) ↔
      (∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.map x - y ∈ N.boundaries n) ∧
        ∀ x ∈ M.cycles n, f.map x ∈ N.boundaries n → x ∈ M.boundaries n := by
  refine and_comm.trans (and_congr ⟨fun h y hy => ?_, fun h z => ?_⟩
    ((injective_iff_map_eq_zero (f.onHomology n)).trans
      ⟨fun h x hx hb => ?_, fun h z hz => ?_⟩))
  · obtain ⟨z, hz⟩ := h (⟨y, hy⟩ : N.cycles n)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hz' := neg_mem (QuotientAddGroup.eq.1 hz)
    rw [neg_add_rev, neg_neg, neg_add_eq_sub] at hz'
    exact ⟨x.1, x.2, hz'⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨x, hx, hxy⟩ := h y hy
    refine ⟨((⟨x, hx⟩ : M.cycles n) : M.homology n), QuotientAddGroup.eq.2 ?_⟩
    have := neg_mem hxy
    rw [neg_sub, ← neg_add_eq_sub] at this
    exact this
  · exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M.cycles n)).1
      (h _ ((QuotientAddGroup.eq_zero_iff _).2 hb))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (QuotientAddGroup.eq_zero_iff _).2 (h x hx
      ((QuotientAddGroup.eq_zero_iff (N := (N.boundaries n).addSubgroupOf (N.cycles n)) _).1 hz))

/-- The order of the modules plays no part: a map of tuples along a permutation is a
quasi-isomorphism exactly when its maps of modules are bijective on all homology groups. -/
theorem isQuasiIso_permHom_iff {m : ℕ} {M : Fin m → DGModule A.obj} {N : Fin m → DGModule B.obj}
    (σ : Equiv.Perm (Fin m)) (f : ∀ a, SemilinearMap φ (M (σ a)) (N a)) :
    ModuleTuple.IsQuasiIso (SemilinearMap.permHom σ f) ↔
      ∀ a n, Function.Bijective ((f a).onHomology n) := by
  have hs : ∀ (a : Fin m) (n : ℤ) (x : (M (σ a)).carrier) (hx : x ∈ (M (σ a)).deg n),
      MultilinearMap.single ((SemilinearMap.permHom σ f).maps a) (σ a) n x hx = (f a).map x :=
    fun a n x hx => by
      show (f a).map (DGModule.slot (M := M) _ (σ a) ⟨n, x, hx⟩ (σ a)).val = (f a).map x
      simp
  refine ⟨fun h a n => ((f a).bijective_onHomology_iff n).2 ?_, fun h => ⟨⟨fun a => some (σ a),
    funext fun a => congrArg some (σ.apply_symm_apply a),
    funext fun a => congrArg some (σ.symm_apply_apply a)⟩, fun b a hab n => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := h.2 (σ a) a (congrArg some (σ.symm_apply_apply a)) n
    refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ((hs a n x hx.1).symm ▸ hb)⟩
    obtain ⟨x, hx, hxy⟩ := h₁ y hy
    exact ⟨x, hx, hs a n x hx.1 ▸ hxy⟩
  · obtain rfl : b = σ a := σ.symm_apply_eq.1 (Option.some_injective _ hab)
    obtain ⟨h₁, h₂⟩ := ((f a).bijective_onHomology_iff n).1 (h a n)
    refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx (hs a n x hx.1 ▸ hb)⟩
    obtain ⟨x, hx, hxy⟩ := h₁ y hy
    exact ⟨x, hx, (hs a n x hx.1).symm ▸ hxy⟩

/-- Every map of tuples with a bijection of positions is given by a permutation and maps of
modules. -/
theorem exists_permHom_eq {R : Type v} [CommRing R] {A B : CommDGAlgCat.{v} R} {m : ℕ}
    {M : Fin m → DGModule A.obj} {N : Fin m → DGModule B.obj}
    (g : (⟨A, FinPtd.of m, M⟩ : ModuleTuple.{v} R) ⟶ ⟨B, FinPtd.of m, N⟩) [hg : IsIso g.indexHom] :
    ∃ (σ : Equiv.Perm (Fin m)) (f : ∀ a, SemilinearMap g.algHom (M (σ a)) (N a)),
      SemilinearMap.permHom σ f = g := by
  obtain ⟨φ, α, g⟩ := g
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin m), α = fun a => some (σ.symm a) := by
    obtain ⟨β, -, hβ⟩ := hg
    choose s _ hs using fun a => Option.bind_eq_some_iff.1 (congrFun hβ a)
    let σ := Equiv.ofBijective s <| Finite.injective_iff_bijective.1 fun a b h =>
      Option.some_injective _ ((hs a).symm.trans ((congrArg α h).trans (hs b)))
    refine ⟨σ, funext fun b => ?_⟩
    obtain ⟨a, rfl⟩ := σ.surjective b
    exact (hs a).trans (congrArg some (σ.symm_apply_apply a).symm)
  choose f hmem hsmul hd hf using fun a => (g a).exists_eq_ofSemilinear (fibre_perm σ a)
  exact ⟨σ, fun a => ⟨f a, hmem a, hsmul a, hd a⟩,
    ModuleTuple.Hom.ext rfl rfl fun a x => congrArg (MultilinearMap.toFun · x) (hf a).symm⟩

/-- The modules of a tuple may be put in another order. -/
theorem isQuasiIso_permHom_id {m : ℕ} (M : Fin m → DGModule A.obj) (σ : Equiv.Perm (Fin m)) :
    ModuleTuple.IsQuasiIso
      (SemilinearMap.permHom (N := fun a => M (σ a)) σ fun a => SemilinearMap.id (M (σ a))) :=
  (isQuasiIso_permHom_iff σ _).2 fun a n =>
    ((SemilinearMap.id (M (σ a))).bijective_onHomology_iff n).2
      ⟨fun y hy => ⟨y, hy, (sub_self (G := (M (σ a)).carrier) y).symm ▸ zero_mem _⟩, fun _ _ h => h⟩

/-- A map `(A, M₁, …, Mₘ) ⟶ (B, N₁, …, Nₘ)` with the identity on positions is a quasi-isomorphism
exactly when each `Mᵢ → Nᵢ` is bijective on all homology groups. -/
theorem isQuasiIso_tupleHom_iff {m : ℕ} {M : Fin m → DGModule A.obj} {N : Fin m → DGModule B.obj}
    (f : ∀ a, SemilinearMap φ (M a) (N a)) :
    ModuleTuple.IsQuasiIso (SemilinearMap.tupleHom f) ↔
      ∀ a n, Function.Bijective ((f a).onHomology n) :=
  isQuasiIso_permHom_iff (Equiv.refl _) f

/-- A map of tuples with one module is a quasi-isomorphism exactly when it is bijective on all
homology groups of the modules. -/
theorem isQuasiIso_hom_iff (f : SemilinearMap φ M N) :
    ModuleTuple.IsQuasiIso f.hom ↔ ∀ n, Function.Bijective (f.onHomology n) :=
  (isQuasiIso_tupleHom_iff _).trans Fin.forall_fin_one

/-- The same, in terms of cycles and boundaries. -/
theorem isQuasiIso_hom_iff_forall (f : SemilinearMap φ M N) :
    ModuleTuple.IsQuasiIso f.hom ↔ ∀ n,
      (∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.map x - y ∈ N.boundaries n) ∧
        ∀ x ∈ M.cycles n, f.map x ∈ N.boundaries n → x ∈ M.boundaries n :=
  (isQuasiIso_hom_iff f).trans (forall_congr' f.bijective_onHomology_iff)

/-- A map of dg algebras, as a map of the algebras as modules over themselves. -/
def SemilinearMap.ofAlgebras (φ : A ⟶ B) :
    SemilinearMap φ (DGModule.self A.obj) (DGModule.self B.obj) where
  map := φ.hom.toAlgHom.toRingHom.toAddMonoidHom
  mem h := φ.hom.map_mem h
  smul r x := map_mul φ.hom.toAlgHom r x
  d x := φ.hom.map_d x

/-- On the algebras as modules over themselves the notion is the one for maps of dg algebras.  So
a map of pairs of an algebra and a module is a weak equivalence if it is a quasi-isomorphism
here and stays one with the algebras added as modules. -/
theorem isQuasiIso_ofAlgebras_iff (φ : A ⟶ B) :
    ModuleTuple.IsQuasiIso (SemilinearMap.ofAlgebras φ).hom ↔ DGAlgCat.IsQuasiIso φ.hom := by
  have hd : ∀ (A : DGAlgCat.{v} R) {i j : ℤ} (_ : j + 1 = i) (x : A.deg i),
      ((A.toChainComplex.d i j).hom x : A.deg j).1 = A.d x.1 := fun A i j h x => by
    subst h
    simp only [DGAlgCat.toChainComplex, ChainComplex.of_d]
    rfl
  refine (isQuasiIso_hom_iff_forall _).trans (Iff.trans (forall_congr' fun n => ?_)
    (quasiIso_iff (DGAlgCat.Hom.toChainMap φ.hom)).symm)
  refine Iff.trans (and_congr ⟨fun h z hz => ?_, fun h y hy => ?_⟩
    ⟨fun h x w hx hw => ?_, fun h x hx hb => ?_⟩)
    (HomologicalComplex.moduleCat_quasiIsoAt_iff (DGAlgCat.Hom.toChainMap φ.hom)
      (n + 1) n (n - 1) (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)).symm
  · obtain ⟨x, hx, w, hw, e⟩ := h (show B.obj.deg n from z).1
      ⟨(show B.obj.deg n from z).2, (hd B.obj (sub_add_cancel n 1) _).symm.trans
        (congrArg Subtype.val hz)⟩
    refine ⟨(⟨x, hx.1⟩ : A.obj.deg n), (⟨-w, neg_mem hw⟩ : B.obj.deg (n + 1)),
      Subtype.ext ((hd A.obj (sub_add_cancel n 1) _).trans hx.2), Subtype.ext ?_⟩
    have e' : B.obj.d (-w) = (show B.obj.deg n from z).1 - φ.hom.toAlgHom x :=
      (map_neg B.obj.d w).trans ((congrArg Neg.neg e).trans (neg_sub _ _))
    exact (add_sub_cancel (φ.hom.toAlgHom x) _).symm.trans (congrArg (φ.hom.toAlgHom x + ·)
      (e'.symm.trans (hd B.obj rfl ⟨-w, neg_mem hw⟩).symm))
  · obtain ⟨x, w, hx, e⟩ := h (⟨y, hy.1⟩ : B.obj.deg n)
      (Subtype.ext ((hd B.obj (sub_add_cancel n 1) _).trans hy.2))
    refine ⟨(show A.obj.deg n from x).1, ⟨(show A.obj.deg n from x).2,
      (hd A.obj (sub_add_cancel n 1) _).symm.trans (congrArg Subtype.val hx)⟩,
      -(show B.obj.deg (n + 1) from w).1, neg_mem (show B.obj.deg (n + 1) from w).2, ?_⟩
    have e' : y = φ.hom.toAlgHom (show A.obj.deg n from x).1 +
        B.obj.d (show B.obj.deg (n + 1) from w).1 :=
      (congrArg Subtype.val e).trans (congrArg (_ + ·) (hd B.obj rfl _))
    refine (map_neg B.obj.d _).trans ?_
    rw [e']
    exact (sub_add_cancel_left _ _).symm
  · obtain ⟨y, hy, e⟩ := h (show A.obj.deg n from x).1 ⟨(show A.obj.deg n from x).2,
      (hd A.obj (sub_add_cancel n 1) _).symm.trans (congrArg Subtype.val hx)⟩
      ⟨(show B.obj.deg (n + 1) from w).1, (show B.obj.deg (n + 1) from w).2,
        (hd B.obj rfl _).symm.trans (congrArg Subtype.val hw).symm⟩
    exact ⟨(⟨y, hy⟩ : A.obj.deg (n + 1)),
      Subtype.ext (Eq.trans (show _ = A.obj.d y from e.symm) (hd A.obj rfl ⟨y, hy⟩).symm)⟩
  · obtain ⟨w, hw, e⟩ := hb
    obtain ⟨y, hy⟩ := h (⟨x, hx.1⟩ : A.obj.deg n) (⟨w, hw⟩ : B.obj.deg (n + 1))
      (Subtype.ext ((hd A.obj (sub_add_cancel n 1) _).trans hx.2))
      (Subtype.ext (Eq.trans (show _ = B.obj.d w from e.symm) (hd B.obj rfl ⟨w, hw⟩).symm))
    exact ⟨(show A.obj.deg (n + 1) from y).1, (show A.obj.deg (n + 1) from y).2,
      (hd A.obj rfl _).symm.trans (congrArg Subtype.val hy).symm⟩

/-- A module with scalars restricted along a map of algebras maps to the module. -/
def SemilinearMap.ofRestrict (φ : A ⟶ B) (N : DGModule B.obj) :
    SemilinearMap φ (DGModule.restrictScalars φ.hom N) N where
  map := AddMonoidHom.id N.carrier
  mem h := h
  smul _ _ := rfl
  d _ := rfl

/-- This map is a quasi-isomorphism, for every map of algebras. -/
theorem isQuasiIso_ofRestrict (φ : A ⟶ B) (N : DGModule B.obj) :
    ModuleTuple.IsQuasiIso (SemilinearMap.ofRestrict φ N).hom :=
  (isQuasiIso_hom_iff_forall _).2 fun n =>
    ⟨fun y hy => ⟨y, hy, (sub_self (G := N.carrier) y).symm ▸ zero_mem (N.boundaries n)⟩,
      fun _ _ h => h⟩

/-- A semilinear map, as a linear map to its target with scalars restricted. -/
def SemilinearMap.toRestrict (f : SemilinearMap φ M N) :
    SemilinearMap (𝟙 A) M (DGModule.restrictScalars φ.hom N) where
  map := f.map
  mem := f.mem
  smul := f.smul
  d := f.d

/-- A map `(A, M₁, …, Mₘ) ⟶ (B, N₁, …, Nₘ)` is a quasi-isomorphism exactly when the maps of
modules over `A` from `Mᵢ` to the restrictions of `Nᵢ` are. -/
theorem isQuasiIso_tupleHom_iff_toRestrict {m : ℕ} {M : Fin m → DGModule A.obj}
    {N : Fin m → DGModule B.obj} (f : ∀ a, SemilinearMap φ (M a) (N a)) :
    ModuleTuple.IsQuasiIso (SemilinearMap.tupleHom f) ↔
      ModuleTuple.IsQuasiIso (SemilinearMap.tupleHom fun a => (f a).toRestrict) :=
  (isQuasiIso_tupleHom_iff f).trans (isQuasiIso_tupleHom_iff fun a => (f a).toRestrict).symm

/-- With the algebras added to the modules the notion is the weak equivalence of algebras with
modules: the map of algebras and the maps of modules are quasi-isomorphisms. -/
theorem isQuasiIso_cons_ofAlgebras_iff {m : ℕ} {M : Fin m → DGModule A.obj}
    {N : Fin m → DGModule B.obj} (f : ∀ a, SemilinearMap φ (M a) (N a)) :
    ModuleTuple.IsQuasiIso (SemilinearMap.tupleHom
      (M := Fin.cons (DGModule.self A.obj) M) (N := Fin.cons (DGModule.self B.obj) N)
      (Fin.cases (SemilinearMap.ofAlgebras φ) f)) ↔
      DGAlgCat.IsQuasiIso φ.hom ∧ ∀ a n, Function.Bijective ((f a).onHomology n) :=
  (isQuasiIso_tupleHom_iff _).trans <| Fin.forall_fin_succ.trans <| and_congr_left' <|
    (isQuasiIso_hom_iff _).symm.trans (isQuasiIso_ofAlgebras_iff φ)

end Semilinear

section TwoTerm

variable {k} (f : k)

/-- The ground ring as an algebra maps to its quotient by `f`. -/
noncomputable def toQuotient :
    groundAlgebra k ⟶ CommDGAlgCat.ofAlgebra k (k ⧸ Ideal.span {f}) :=
  ObjectProperty.homMk
    { toAlgHom := Algebra.ofId k (k ⧸ Ideal.span {f})
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · rw [eq_zero_of_mem_groundDeg k hn hx, map_zero]
          exact zero_mem _
      map_d := fun _ => map_zero _ }

/-- The complex of modules over the ground ring with the ring in the degrees one and zero and `f`
as its differential. -/
noncomputable abbrev twoTerm : DGModule (groundAlgebra k).obj :=
  DGModule.restrictScalars
    (adjoinOddIncl (groundAlgebra k) f (show f ∈ groundDeg k 0 by simp [groundDeg]) rfl).hom
    (DGModule.self (adjoinOdd (groundAlgebra k) f
      (show f ∈ groundDeg k 0 by simp [groundDeg]) rfl).obj)

/-- The quotient by `f`, a module in degree zero. -/
noncomputable abbrev quotientModule : DGModule (groundAlgebra k).obj :=
  DGModule.restrictScalars (toQuotient f).hom (DGModule.self _)

/-- The map of the two-term complex to the quotient. -/
noncomputable def augmentation : SemilinearMap (𝟙 _) (twoTerm f) (quotientModule f) where
  map :=
    { toFun := fun x => Ideal.Quotient.mk (Ideal.span {f}) (show k from OddExtension.fst x)
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add (Ideal.Quotient.mk (Ideal.span {f})) _ _ }
  mem := fun {n x} hx => (toQuotient f).hom.map_mem hx.1
  smul r x := map_mul (Ideal.Quotient.mk (Ideal.span {f})) r (show k from OddExtension.fst x)
  d x := Ideal.Quotient.eq_zero_iff_mem.2 <| by
    have h : (0 : k) + f * OddExtension.snd x ∈ Ideal.span {f} := by
      rw [zero_add]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
    exact h

/-- Where `f` is no zero divisor the two-term complex is a resolution of the quotient by `f`. -/
theorem isQuasiIso_augmentation (hf : ∀ x : k, f * x = 0 → x = 0) :
    ModuleTuple.IsQuasiIso (augmentation f).hom := by
  refine (isQuasiIso_hom_iff_forall _).2 fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain rfl | hn := eq_or_ne n 0
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {f}) y
      refine ⟨OddExtension.mk' (R := (groundAlgebra k).obj) c 0,
        ⟨⟨show c ∈ groundDeg k 0 by simp [groundDeg], zero_mem _⟩, OddExtension.ext ?_ ?_⟩, ?_⟩
      · show (0 : k) + f * 0 = 0
        simp
      · exact neg_zero (G := k)
      · exact (congrArg (· ∈ (quotientModule f).boundaries 0)
          (sub_self (G := k ⧸ Ideal.span {f}) _)).mpr (zero_mem _)
    · obtain rfl : y = (0 : k ⧸ Ideal.span {f}) :=
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := k ⧸ Ideal.span {f}) hn hy.1
      exact ⟨0, zero_mem _, (congrArg (· ∈ (quotientModule f).boundaries n)
        ((sub_zero _).trans (map_zero (augmentation f).map))).mpr (zero_mem _)⟩
  · have h₂ : OddExtension.snd x = (0 : k) :=
      hf _ ((zero_add _).symm.trans (congrArg OddExtension.fst hx.2))
    obtain ⟨z, -, hz⟩ := hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz.symm)
    obtain rfl | hn := eq_or_ne n 0
    · refine ⟨OddExtension.mk' (R := (groundAlgebra k).obj) 0 c,
        ⟨zero_mem _, show c ∈ groundDeg k 0 by simp [groundDeg]⟩, OddExtension.ext ?_ ?_⟩
      · exact ((zero_add _).trans (mul_comm f c)).trans hc
      · exact neg_zero.trans h₂.symm
    · have h₁ : OddExtension.fst x = (0 : k) := eq_zero_of_mem_groundDeg k hn hx.1.1
      exact (OddExtension.ext h₁ h₂ : x = 0) ▸ zero_mem _

/-- Over the integers this gives a quasi-isomorphism that is not injective: the resolution of the
integers modulo two. -/
theorem exists_isQuasiIso_not_injective : ModuleTuple.IsQuasiIso (augmentation (2 : ℤ)).hom ∧
    ¬ Function.Injective (augmentation (2 : ℤ)).map := by
  refine ⟨isQuasiIso_augmentation _ fun x hx => by omega, fun h => ?_⟩
  have h2 := h (a₁ := OddExtension.mk' (R := (groundAlgebra ℤ).obj) (0 : ℤ) (1 : ℤ)) (a₂ := 0) rfl
  exact one_ne_zero (α := ℤ) (congrArg OddExtension.snd h2)

end TwoTerm

end DerivedGeometry.HomologySanity
