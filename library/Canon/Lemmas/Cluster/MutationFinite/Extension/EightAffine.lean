import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type affine `E₇` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches affine `E₈` or elliptic `E₇` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[-1]`. -/
def extTreeEightAffinePart1 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1] 2 0)
    (.branch
      (.big [0, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 8] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 8] [1, 3] 2 0)
      (.big [0, 2, 8] [2] 1 0))
    (.branch
      (.big [0, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [1, 2, 0, 3] 1 0)
      (.branch
        (.big [0, 2, 3, 8] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 8] [1, 2, 3, 0, 4] 1 0)
        (.branch
          (.big [3, 4, 8] [1, 2] 1 0)
          (.branch
            (.big [0, 5, 8] [1] 2 0)
            (.big [0, 1, 5, 8] [1, 2, 0, 3] 1 0)
            (.branch
              (.big [0, 5, 6, 8] [1, 2] 3 0)
              (.branch
                (.big [6, 7, 8] [1] 2 0)
                (.big [0, 5, 6, 7, 8] [1, 2, 3] 4 0)
                (.big [0, 1, 5, 6, 8] [1, 2, 3, 0, 4] 1 0)
                (.big [0, 5, 6, 7, 8] [1, 2, 4] 3 0)
                (.big [6, 7, 8] [2] 1 0))
              (.branch
                (.big [6, 7, 8] [1, 2] 1 0)
                (.big [0, 4, 5, 6, 7, 8] [1, 4, 5, 2, 0, 3, 5] 3 1)
                (.big [0, 1, 2, 3, 4, 5, 8] [4, 5, 0, 6, 2, 3, 1] 5 0)
                (.big [0, 2, 3, 4, 7, 8] [5, 3, 2, 1, 0, 4] 5 0)
                (.big [4, 7, 8] [2, 1] 2 0))
              (.branch
                (.big [0, 7, 8] [0, 2, 1] 2 0)
                (.big [0, 1, 5, 6, 8] [1, 2, 4, 0, 3] 1 0)
                (.big [0, 5, 6, 7, 8] [1, 4, 2, 0] 3 2)
                (.big [0, 5, 6, 7, 8] [1, 2, 4] 3 0)
                (.big [6, 7, 8] [0] 2 1))
              (.big [0, 5, 6, 8] [1, 3] 2 0))
            (.big [0, 4, 5, 8] [0, 2, 3, 0] 3 1)
            (.big [0, 5, 8] [2] 1 0))
          (.branch
            (.big [0, 5, 8] [1] 2 0)
            (.big [0, 1, 5, 8] [1, 2, 0, 3] 1 0)
            (.branch
              (.big [0, 5, 6, 8] [1, 2] 3 0)
              (.branch
                (.big [6, 7, 8] [1] 2 0)
                (.big [0, 5, 6, 7, 8] [1, 2, 3] 4 0)
                (.big [0, 1, 5, 6, 8] [1, 2, 3, 0, 4] 1 0)
                (.big [0, 5, 6, 7, 8] [1, 2, 4] 3 0)
                (.big [6, 7, 8] [2] 1 0))
              (.branch
                (.big [6, 7, 8] [1, 2] 1 0)
                (.big [0, 2, 5, 6, 7, 8] [4, 1, 3, 0, 5, 2, 0] 2 1)
                (.big [0, 1, 2, 3, 5, 8] [2, 1, 0, 5, 4, 3, 1, 2, 0] 5 1)
                (.big [0, 1, 2, 5, 6, 7, 8] [1, 6, 2, 0, 4, 3, 2, 5] 2 1)
                (.big [0, 7, 8] [2, 1] 2 0))
              (.branch
                (.big [0, 7, 8] [0, 2, 1] 2 0)
                (.big [0, 1, 5, 6, 8] [1, 2, 4, 0, 3] 1 0)
                (.big [0, 5, 6, 7, 8] [1, 4, 2, 0] 3 2)
                (.big [0, 5, 6, 7, 8] [1, 2, 4] 3 0)
                (.big [6, 7, 8] [0] 2 1))
              (.big [0, 5, 6, 8] [1, 3] 2 0))
            (.big [0, 1, 5, 8] [1, 3, 0, 2] 1 0)
            (.big [0, 5, 8] [2] 1 0))
          (.branch
            (.big [0, 5, 8] [1] 2 0)
            (.big [0, 4, 5, 8] [2, 3, 0] 3 1)
            (.branch
              (.big [0, 5, 6, 8] [1, 2] 3 0)
              (.big [0, 4, 5, 6, 8] [2, 3, 4, 0] 4 1)
              (.branch
                (.big [6, 7, 8] [1, 2] 1 0)
                (.big [0, 4, 5, 6, 7, 8] [4, 5, 2, 0, 3, 5] 3 1)
                (.big [0, 1, 2, 3, 4, 5, 8] [6, 1, 0, 3, 2, 5, 4] 1 0)
                (.big [0, 2, 5, 6, 7, 8] [5, 1, 0, 3, 2, 0, 4] 2 1)
                (.big [0, 7, 8] [2, 1] 2 0))
              (.branch
                (.big [4, 7, 8] [2, 1] 2 0)
                (.big [0, 1, 5, 6, 8] [1, 2, 4, 0, 3] 1 0)
                (.big [0, 5, 6, 7, 8] [1, 4, 2, 0] 3 2)
                (.big [0, 5, 6, 7, 8] [1, 2, 4] 3 0)
                (.big [6, 7, 8] [0] 2 1))
              (.big [0, 5, 6, 8] [1, 3] 2 0))
            (.big [0, 1, 5, 8] [1, 3, 0, 2] 1 0)
            (.big [0, 5, 8] [2] 1 0))
          (.big [0, 4, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 8] [1, 2, 4, 0, 3] 1 0)
        (.big [0, 2, 3, 8] [1, 3] 2 0))
      (.big [0, 1, 2, 8] [1, 3, 0, 2] 1 0)
      (.big [0, 2, 8] [2] 1 0))
    (.branch
      (.big [0, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [2, 3] 1 0)
      (.big [0, 1, 2, 8] [2, 3, 0, 1] 2 0)
      (.big [0, 1, 2, 8] [0, 1, 2] 3 0)
      (.big [0, 2, 8] [2] 1 0))
    (.big [0, 1, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1]` is correct. -/
theorem check_extTreeEightAffinePart1 :
    extTreeEightAffinePart1.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [-1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, -1]`. -/
def extTreeEightAffinePart2 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 1, 5, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 5, 8] [1, 2, 3, 4] 5 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [1, 2, 3, 4, 5] 6 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 8] [3, 1, 2, 5, 0, 5] 4 0)
          (.big [0, 1, 2, 3, 4, 8] [2, 1, 5, 0, 3, 5] 4 3)
          (.big [0, 1, 2, 3, 7, 8] [1, 2, 3, 5, 0] 5 4)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [3, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 5, 8] [1, 2, 3, 5] 4 0)
      (.big [0, 1, 5, 8] [1, 3] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart2 :
    extTreeEightAffinePart2.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 0]`. -/
def extTreeEightAffinePart3 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [0, 1, 5, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 4, 5, 8] [1, 2, 3, 4, 5] 6 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 5, 6, 7, 8] [3, 2, 1, 4, 0, 5] 4 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 7, 8] [2, 4, 1, 0, 5, 6, 2, 3] 6 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [4, 2, 1, 5, 3, 0, 6] 5 0)
          (.big [0, 1, 2, 3, 4, 6, 7, 8] [5, 3, 1, 2, 4, 7, 0] 7 6)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 1, 4, 5, 6, 8] [1, 5, 3, 0, 2, 4] 5 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [4, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 4, 5, 8] [1, 0, 3, 4, 0] 4 2)
      (.big [0, 1, 5, 8] [1, 3] 2 0))
    (.branch
      (.big [0, 1, 5, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 5, 8] [1, 2, 3, 0, 4] 2 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 5, 6, 8] [4, 1, 2, 3, 0, 5] 2 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 7, 8] [5, 3, 4, 2, 0, 6, 1, 0] 2 1)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 5, 1, 0, 3, 4, 7, 5, 2, 1, 0, 4, 6] 2 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 4, 1, 5, 0, 7, 3, 6, 2] 6 0)
          (.big [1, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 5, 6, 8] [2, 1, 5, 3, 0, 4] 2 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [1, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [1, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 2, 5, 8] [1, 2, 4, 0, 3] 2 0)
      (.big [0, 1, 5, 8] [1, 3] 2 0))
    (.branch
      (.big [0, 1, 5, 8] [1, 2] 3 0)
      (.big [0, 1, 4, 5, 8] [1, 3, 4, 0] 4 2)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 4, 5, 6, 8] [1, 3, 4, 5, 0] 5 2)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [8, 6, 3, 7, 5, 1, 2] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [6, 1, 3, 5, 0, 4, 2, 0] 5 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [8, 3, 6, 7, 4, 1, 2, 5] 8 0)
          (.big [1, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [4, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 5, 6, 8] [5, 3, 1, 2, 0, 4] 2 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [1, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [1, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 2, 5, 8] [1, 2, 4, 0, 3] 2 0)
      (.big [0, 1, 5, 8] [1, 3] 2 0))
    (.big [1, 4, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart3 :
    extTreeEightAffinePart3.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 1]`. -/
def extTreeEightAffinePart4 : ExtTree :=
  .branch
    (.big [1, 4, 8] [0, 2, 1] 2 0)
    (.branch
      (.big [0, 1, 5, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 5, 8] [1, 2, 4, 5] 3 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [1, 2, 4, 5, 6] 3 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 1, 5, 0, 4, 3] 5 0)
          (.big [0, 1, 2, 3, 5, 8] [4, 5, 2, 0, 3, 1, 0] 4 1)
          (.big [0, 1, 3, 5, 6, 7, 8] [6, 1, 3, 4, 5, 0, 5] 2 0)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 6, 8] [5, 4, 1, 2, 3, 0] 5 3)
          (.big [0, 1, 5, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [4, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 4, 5, 8] [1, 0, 3, 4, 0] 4 2)
      (.big [0, 1, 5, 8] [1, 3] 2 0))
    (.big [0, 1, 2, 3, 4, 8] [1, 2, 5, 3, 0] 4 3)
    (.big [1, 3, 4, 8] [1, 3, 2] 3 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart4 :
    extTreeEightAffinePart4.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1, 0]`. -/
def extTreeEightAffinePart5 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightAffinePart2
    extTreeEightAffinePart3
    extTreeEightAffinePart4
    (.big [1, 3, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1, 0]` is correct. -/
theorem check_extTreeEightAffinePart5 :
    extTreeEightAffinePart5.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart2
    check_extTreeEightAffinePart3
    check_extTreeEightAffinePart4
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, -1, 1]`. -/
def extTreeEightAffinePart6 : ExtTree :=
  .branch
    (.big [1, 3, 8] [0, 2, 1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [1, 3, 4, 8] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [0, 1, 5, 8] [1, 2] 3 0)
        (.big [0, 1, 2, 5, 8] [1, 3, 4] 2 0)
        (.big [0, 1, 2, 5, 8] [1, 3, 4, 0, 2] 3 0)
        (.big [0, 1, 2, 5, 8] [0, 2, 3, 4] 1 0)
        (.big [0, 1, 5, 8] [1, 3] 2 0))
      (.big [1, 3, 4, 8] [1, 2, 3, 1] 3 0)
      (.big [3, 4, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 8] [1, 4, 2, 0] 3 2)
    (.big [0, 1, 2, 3, 8] [1, 2, 4] 3 0)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, -1, 1]` is correct. -/
theorem check_extTreeEightAffinePart6 :
    extTreeEightAffinePart6.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1]`. -/
def extTreeEightAffinePart7 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [1, 2] 3 0)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 3] 4 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 3, 0, 4] 3 0)
      (.big [0, 1, 2, 3, 8] [1, 2, 4] 3 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightAffinePart5
    extTreeEightAffinePart6
    (.big [0, 1, 2, 8] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeEightAffinePart7 :
    extTreeEightAffinePart7.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightAffinePart5
    check_extTreeEightAffinePart6
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeEightAffinePart8 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.big [0, 2, 3, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [0, 2, 3, 4, 8] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [0, 2, 5, 8] [1, 2] 3 0)
        (.big [0, 1, 2, 5, 8] [1, 2, 3, 0, 4] 1 0)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [6, 7, 8] [1] 2 0)
            (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 2, 5, 6, 7, 8] [1, 3, 5, 0, 2, 5] 4 2)
            (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
            (.big [6, 7, 8] [2] 1 0))
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [0, 2, 3, 5, 6, 7, 8] [1, 5, 4, 2, 6, 0, 3, 6] 3 1)
            (.big [0, 1, 2, 3, 5, 6, 8] [2, 4, 0, 5, 1, 3, 6, 0, 4] 5 0)
            (.big [0, 1, 2, 5, 6, 7, 8] [2, 4, 3, 6, 1, 0, 5] 1 0)
            (.big [2, 7, 8] [2, 1] 2 0))
          (.branch
            (.big [2, 7, 8] [0, 2, 1] 2 0)
            (.big [0, 2, 3, 5, 6, 8] [5, 1, 3, 2, 0, 4] 2 0)
            (.big [0, 2, 5, 6, 7, 8] [2, 3, 1, 0, 5, 3] 5 4)
            (.big [2, 6, 7, 8] [1, 3, 2] 3 0)
            (.big [6, 7, 8] [0] 2 1))
          (.big [2, 6, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 5, 8] [1, 2, 4, 0, 3] 1 0)
        (.big [0, 2, 5, 8] [1, 3] 2 0))
      (.big [0, 2, 3, 4, 8] [2, 4, 1, 3] 1 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0))
    (.big [0, 2, 3, 8] [3, 1, 2] 1 0)
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart8 :
    extTreeEightAffinePart8.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeEightAffinePart9 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 5, 8] [4, 2, 5, 0, 1, 5] 3 1)
          (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [5, 3, 4, 2, 1, 0, 6] 1 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8] [2, 6, 1, 4, 7, 0, 5, 7, 5] 7 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [3, 6, 2, 7, 0, 4, 1, 5, 7, 0, 7] 6 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [3, 7, 2, 5, 1, 4, 0, 6] 1 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 6, 8] [2, 6, 1, 4, 5, 0, 5] 3 0)
          (.big [0, 2, 3, 5, 6, 7, 8] [3, 6, 2, 4, 1, 0, 4] 5 1)
          (.big [3, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [3, 6, 8] [0, 2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [3, 6, 7, 8] [0, 2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 5, 8] [3, 5, 1, 2, 0, 4] 1 0)
          (.big [3, 6, 7, 8] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 5, 6, 8] [2, 5, 1, 3, 0] 4 3)
          (.big [0, 2, 3, 5, 6, 8] [2, 5, 1, 3, 0] 4 3)
          (.big [3, 5, 6, 7, 8] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [3, 5, 6, 8] [1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [3, 5, 8] [2, 1] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart9 :
    extTreeEightAffinePart9.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeEightAffinePart10 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 8] [1, 2] 3 0)
        (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
        (.big [0, 2, 3, 4, 5, 6, 8] [3, 4, 1, 6, 0, 2, 5, 6] 4 2)
        (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 2, 3, 4, 5, 6, 7, 8] [5, 2, 4, 1, 0, 7, 3, 0, 3] 6 0)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 3, 7, 1, 0, 5, 2, 4, 0, 8, 1] 8 5)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 2, 0, 4, 6, 3, 0, 1, 8, 0, 7, 2, 6, 3, 5, 2, 4] 6 5)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 1, 5, 6, 0, 8, 4, 3, 7, 1] 7 0)
        (.big [4, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [0, 2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [5, 2, 0, 4, 7, 6, 3, 0, 3] 1 0)
        (.big [0, 2, 3, 4, 5, 6, 7, 8] [1, 2, 4, 1, 3, 5, 0, 7, 5] 7 6)
        (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [4, 6, 8] [2, 1] 2 0))
    (.branch
      (.big [4, 6, 8] [0, 2, 1] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [4, 6, 7, 8] [0, 2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 8] [3, 1, 2, 0, 6, 5, 4, 0] 4 1)
        (.big [4, 6, 7, 8] [1, 2, 3, 1] 3 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 2, 3, 4, 5, 6, 8] [6, 2, 3, 1, 4, 0] 5 4)
        (.big [0, 2, 3, 4, 5, 6, 8] [6, 3, 4, 1, 0, 5, 2] 4 0)
        (.big [4, 5, 6, 7, 8] [1, 2, 4, 3] 4 0)
        (.big [5, 6, 7, 8] [0, 1] 3 2))
      (.big [4, 5, 6, 8] [1, 3, 2] 3 0)
      (.big [5, 6, 8] [0] 2 1))
    (.big [4, 5, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart10 :
    extTreeEightAffinePart10.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeEightAffinePart11 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 8] [1, 2] 3 0)
        (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
        (.big [0, 1, 2, 3, 5, 6, 8] [4, 3, 6, 0, 2, 5, 1, 6, 0, 6] 3 0)
        (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 3, 5, 6, 8, 0, 2, 7, 1, 5, 0, 8, 0] 8 4)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [7, 3, 5, 0, 2, 1, 3, 0, 6, 1, 3, 8, 5, 7, 6, 4, 7, 0, 4, 5, 2, 7] 6 2)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [1, 5, 0, 3, 2, 6, 8, 1, 3, 5, 3, 0, 7, 4, 1, 2, 8, 3, 1] 7 3)
        (.big [6, 7, 8] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 2, 0, 4, 6, 3, 1, 7, 0, 8, 2, 0] 8 3)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 4, 5, 0, 1, 2, 4, 0, 6, 3, 4, 1, 7, 0, 8, 5, 6, 1] 6 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 2, 5, 8, 0, 1, 3, 7, 6, 0, 5, 0] 5 4)
        (.big [5, 6, 7, 8] [1, 0, 2, 3] 2 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [5, 6, 8] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [6, 7, 8] [1] 2 0)
        (.big [6, 7, 8] [1, 0, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 6, 0, 4, 1, 3, 0, 5, 7, 2, 3] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [1, 0, 3, 2, 5, 6, 0, 4, 3, 1, 7, 4, 0, 7, 3, 5, 8, 7] 5 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 3, 2, 0, 8, 6, 7, 2, 1, 5, 7, 1, 4] 5 1)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 5, 6, 8] [4, 0, 3, 5, 6, 1, 2, 4, 0, 4] 3 0)
        (.big [0, 1, 2, 5, 6, 7, 8] [3, 2, 0, 6, 3, 1, 3, 2, 4, 3] 5 4)
        (.big [0, 5, 6, 7, 8] [2, 1, 4, 0, 3] 4 1)
        (.big [5, 6, 7, 8] [0, 1] 3 2))
      (.big [0, 5, 6, 8] [1, 0, 2, 3] 2 0)
      (.big [5, 6, 8] [0] 2 1))
    (.big [0, 5, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart11 :
    extTreeEightAffinePart11.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeEightAffinePart12 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [5, 6, 7, 8] [1, 2] 3 0)
        (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
        (.big [0, 2, 3, 4, 5, 6, 8] [4, 2, 6, 5, 0, 1, 0, 3] 5 1)
        (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [6, 3, 2, 0, 4, 7, 5, 0, 5] 1 0)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 8, 6, 7, 5, 0, 4, 2, 0, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 1, 0, 5, 3, 7, 0, 1, 4, 6, 2, 1, 0, 1, 6, 5, 7, 0, 6, 8] 7 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 5, 6, 0, 7, 1, 0, 2, 8, 4, 1, 0] 8 4)
        (.big [4, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [3, 5, 6, 2, 0, 7, 4, 6, 4] 6 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [5, 6, 3, 0, 7, 1, 2, 6, 4] 6 1)
        (.big [4, 6, 7, 8] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [4, 6, 8] [0, 2, 1] 2 0))
    (.branch
      (.big [4, 6, 8] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [4, 6, 7, 8] [2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 8] [3, 5, 0, 1, 2, 6, 5, 4] 5 1)
        (.big [4, 6, 7, 8] [2, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 2, 3, 4, 5, 7, 8] [4, 0, 6, 2, 1, 4, 3, 4] 5 3)
        (.big [0, 2, 3, 4, 5, 6, 8] [4, 2, 1, 0, 6, 3, 4, 5] 6 3)
        (.big [4, 5, 6, 7, 8] [1, 0, 2, 4, 3] 4 0)
        (.big [5, 6, 7, 8] [0, 1] 3 2))
      (.big [4, 5, 6, 8] [0, 1, 3, 2] 3 0)
      (.big [5, 6, 8] [0] 2 1))
    (.big [0, 5, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart12 :
    extTreeEightAffinePart12.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeEightAffinePart13 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    extTreeEightAffinePart10
    extTreeEightAffinePart11
    extTreeEightAffinePart12
    (.big [3, 4, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart13 :
    extTreeEightAffinePart13.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart10
    check_extTreeEightAffinePart11
    check_extTreeEightAffinePart12
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeEightAffinePart14 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 8] [0, 2] 1 0)
      (.big [4, 5, 8] [0, 2, 0] 2 1)
      (.branch
        (.big [4, 6, 8] [0, 2] 1 0)
        (.big [4, 6, 8] [0, 2, 0] 2 1)
        (.branch
          (.big [4, 7, 8] [0, 2] 1 0)
          (.big [4, 7, 8] [0, 2, 0] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 5, 0, 6, 1, 3, 8, 0, 7, 4, 6, 5] 7 6)
          (.big [4, 7, 8] [2, 0] 2 1)
          (.big [4, 7, 8] [2] 1 0))
        (.big [4, 6, 8] [2, 0] 2 1)
        (.big [4, 6, 8] [2] 1 0))
      (.big [4, 5, 8] [2, 0] 2 1)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 5, 8] [4, 2, 5, 1, 0, 3] 1 0)
          (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [5, 6, 4, 2, 1, 0, 3] 1 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [6, 4, 7, 2, 0, 3, 5, 0, 1] 5 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 6, 0, 5, 0, 6, 3, 0, 4, 1, 7, 2, 6, 3, 8, 5, 0, 1] 6 5)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 0, 1, 5, 4, 0, 6, 3, 2, 7, 4] 7 6)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [4, 2, 0, 5, 1, 3, 0, 6] 1 0)
          (.big [0, 2, 3, 5, 6, 7, 8] [3, 4, 1, 0, 6, 2, 4, 2] 5 4)
          (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [4, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [3, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [3, 6, 7, 8] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 5, 8] [2, 0, 4, 1, 3, 0, 5] 1 0)
          (.big [4, 6, 7, 8] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 5, 7, 8] [3, 0, 5, 1, 3, 2, 3] 4 2)
          (.big [0, 2, 3, 5, 6, 8] [3, 1, 0, 2, 4, 5, 0] 5 3)
          (.big [4, 5, 6, 7, 8] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [4, 5, 6, 8] [1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [4, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 5, 6, 8] [2, 1, 3] 1 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 5, 6, 7, 8] [2, 3, 1, 4] 1 0)
          (.big [0, 2, 3, 4, 5, 8] [1, 2, 4, 0, 5, 2] 5 3)
          (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 8] [4, 6, 1, 5, 2, 0] 3 2)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8] [1, 2, 0, 7, 5, 4, 2, 6, 7] 6 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 6, 2, 3, 0, 4, 5, 8, 1, 0, 2, 0] 7 2)
          (.big [0, 2, 3, 4, 5, 6, 7, 8] [1, 2, 4, 0, 7, 5, 6, 2, 6] 3 2)
          (.big [3, 7, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 6, 8] [1, 2, 4, 0, 6, 5, 2, 3] 6 5)
          (.big [0, 2, 3, 4, 5, 6, 8] [4, 5, 1, 6, 2, 0, 5, 2] 3 0)
          (.big [3, 6, 7, 8] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [3, 6, 7, 8] [2, 3, 1] 3 0)
          (.big [0, 2, 3, 4, 5, 8] [1, 2, 0, 5, 4, 2, 4] 3 2)
          (.big [3, 6, 7, 8] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 5, 6, 8] [1, 2, 5, 0, 3, 2] 4 3)
          (.big [0, 2, 3, 4, 5, 8] [1, 4, 0, 5, 2, 4] 3 2)
          (.big [3, 5, 6, 7, 8] [2, 0, 1, 4, 3] 4 0)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [3, 5, 6, 8] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [0, 5, 8] [0, 1, 2] 1 0))
    (.big [2, 3, 4, 8] [1, 0, 2, 3] 2 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart14 :
    extTreeEightAffinePart14.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeEightAffinePart15 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightAffinePart9
    extTreeEightAffinePart13
    extTreeEightAffinePart14
    (.big [2, 3, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart15 :
    extTreeEightAffinePart15.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart9
    check_extTreeEightAffinePart13
    check_extTreeEightAffinePart14
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]`. -/
def extTreeEightAffinePart16 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [3, 4, 5, 8] [1, 0, 3, 0] 3 2)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.big [3, 4, 6, 8] [1, 0, 3, 0] 3 2)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [3, 4, 7, 8] [1, 0, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [1, 0, 4, 6, 5, 2, 3, 8, 0, 1, 7] 5 0)
          (.big [3, 4, 7, 8] [1, 3, 0] 3 2)
          (.big [3, 4, 7, 8] [1, 3] 2 0))
        (.big [3, 4, 6, 8] [1, 3, 0] 3 2)
        (.big [3, 4, 6, 8] [1, 3] 2 0))
      (.big [3, 4, 5, 8] [1, 3, 0] 3 2)
      (.big [3, 4, 5, 8] [1, 3] 2 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 1, 2, 5, 8] [1, 3, 4, 0, 2] 1 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 2, 5, 6, 7, 8] [3, 5, 2, 1, 0, 1] 4 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 7, 8] [4, 5, 6, 3, 1, 0, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 2, 1, 0, 5, 3, 2, 7, 8, 1, 3, 7, 5, 2, 6, 4, 1, 8, 5] 6 1)
          (.big [0, 1, 2, 5, 6, 7, 8] [4, 3, 0, 5, 2, 0, 6, 1, 0] 6 5)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 5, 6, 8] [3, 0, 4, 2, 0, 1, 5, 0] 5 4)
          (.big [0, 2, 5, 6, 7, 8] [2, 3, 0, 5, 1, 3, 1] 4 3)
          (.big [3, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [2, 6, 7, 8] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 5, 8] [1, 0, 2, 3, 4, 1, 0] 4 3)
          (.big [3, 6, 7, 8] [1, 2, 3, 1] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 5, 7, 8] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 2, 5, 6, 8] [1, 0, 4, 2, 1] 3 2)
          (.big [3, 5, 6, 7, 8] [1, 2, 4, 3] 4 0)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [3, 5, 6, 8] [1, 3, 2] 3 0)
        (.big [5, 6, 8] [0] 2 1))
      (.big [3, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [3, 4, 5, 8] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.big [3, 4, 6, 8] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [3, 4, 7, 8] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 0, 2, 1, 8, 0, 3, 4, 7, 6, 5, 8] 5 0)
          (.big [3, 4, 7, 8] [1, 0, 3, 1] 3 2)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.big [3, 4, 6, 8] [1, 0, 3, 1] 3 2)
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [3, 4, 5, 8] [1, 0, 3, 1] 3 2)
      (.big [3, 5, 8] [2, 1] 2 0))
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]` is correct. -/
theorem check_extTreeEightAffinePart16 :
    extTreeEightAffinePart16.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeEightAffinePart17 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 2, 3, 5, 8] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 5, 6, 8] [4, 5, 3, 1, 0] 2 1)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 5, 6, 7, 8] [5, 6, 3, 4, 1, 0] 2 1)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 4, 0, 5, 1, 3, 7, 0, 2, 0] 6 2)
          (.big [0, 2, 4, 5, 6, 7, 8] [1, 4, 0, 6, 3, 1, 5, 1] 5 2)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 3, 5, 6, 8] [1, 3, 0, 5, 4, 1, 4] 2 1)
          (.big [0, 2, 3, 5, 6, 8] [3, 4, 5, 0, 1, 4] 2 1)
          (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [4, 6, 8] [2, 1] 2 0))
      (.big [0, 2, 4, 5, 8] [0, 1, 3, 4, 0] 4 2)
      (.big [4, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 2, 3, 5, 8] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 2, 3, 5, 6, 8] [4, 5, 3, 1, 0] 2 1)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 5, 6, 7, 8] [3, 5, 1, 4, 0, 6, 1] 6 2)
          (.big [0, 1, 2, 3, 5, 6, 8] [2, 4, 0, 3, 1, 6, 4, 5, 2, 0] 2 1)
          (.big [0, 2, 3, 5, 6, 7, 8] [3, 1, 6, 0, 4, 2, 1, 5] 2 1)
          (.big [2, 7, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 3, 5, 6, 8] [1, 3, 0, 5, 2, 4, 1] 5 4)
          (.big [0, 2, 5, 6, 7, 8] [1, 5, 2, 0, 3, 1] 4 3)
          (.big [2, 6, 7, 8] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [2, 6, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [2, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [2, 6, 7, 8] [2, 3, 1] 3 0)
          (.big [0, 2, 3, 4, 5, 8] [4, 1, 0, 5, 2, 4] 3 2)
          (.big [2, 6, 7, 8] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 5, 7, 8] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 2, 5, 6, 8] [1, 0, 4, 2, 1] 3 2)
          (.big [0, 2, 5, 6, 7, 8] [1, 0, 2, 3, 5] 4 1)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [0, 2, 5, 6, 8] [1, 0, 2, 4] 3 1)
        (.big [5, 6, 8] [0] 2 1))
      (.big [0, 2, 5, 8] [0, 1, 2] 3 0))
    (.big [0, 2, 3, 4, 8] [1, 0, 2, 4, 3] 4 1)
    (.big [2, 3, 4, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeEightAffinePart17 :
    extTreeEightAffinePart17.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeEightAffinePart18 : ExtTree :=
  .branch
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [3, 4, 8] [1] 2 0)
      (.big [3, 4, 8] [1, 0, 2] 1 0)
      (.big [3, 4, 8] [2] 1 0)
      (.big [3, 4, 8] [2] 1 0))
    extTreeEightAffinePart16
    extTreeEightAffinePart17
    (.big [0, 2, 3, 8] [1, 0, 2, 3] 2 0)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart18 :
    extTreeEightAffinePart18.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart16
    check_extTreeEightAffinePart17
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeEightAffinePart19 : ExtTree :=
  .branch
    (.big [0, 2, 8] [1, 2] 1 0)
    extTreeEightAffinePart8
    extTreeEightAffinePart15
    extTreeEightAffinePart18
    (.big [0, 2, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeEightAffinePart19 :
    extTreeEightAffinePart19.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart8
    check_extTreeEightAffinePart15
    check_extTreeEightAffinePart18
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, -1]`. -/
def extTreeEightAffinePart20 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 5, 8] [2, 3, 4, 5] 1 0)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [5, 6, 3, 2, 4] 1 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 8] [3, 5, 2, 1, 0, 1] 4 0)
          (.big [0, 1, 2, 3, 5, 8] [3, 4, 5, 2, 0, 1] 4 0)
          (.big [0, 1, 2, 3, 5, 8] [2, 5, 3, 4, 0, 1] 4 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [1, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [6, 3, 4, 2, 1, 0] 5 1)
          (.big [0, 1, 2, 3, 5, 6, 8] [3, 4, 5, 6, 0, 2] 5 1)
          (.big [3, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [3, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 5, 8] [0, 1, 3, 4, 5] 2 0)
      (.big [3, 5, 8] [2, 1] 2 0))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart20 :
    extTreeEightAffinePart20.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, -1]`. -/
def extTreeEightAffinePart21 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [0, 1, 5, 6, 8] [2, 3, 4] 1 0)
      (.branch
        (.big [5, 6, 7, 8] [1, 2] 3 0)
        (.big [0, 1, 5, 6, 7, 8] [2, 3, 4, 5] 1 0)
        (.big [0, 1, 5, 6, 8] [2, 4, 3, 0, 1] 3 0)
        (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 4, 5, 6, 8] [3, 5, 4, 2, 1, 0] 2 1)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [8, 5, 6, 7, 4, 2, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 8] [4, 5, 0, 3, 6, 1, 2, 0] 5 2)
        (.big [0, 1, 4, 5, 6, 7, 8] [6, 3, 1, 4, 5, 0, 2, 6] 5 0)
        (.big [4, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [1, 7, 8] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [7, 3, 5, 0, 6, 4, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [7, 3, 6, 4, 5, 1, 2] 7 0)
        (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [4, 6, 8] [2, 1] 2 0))
    (.big [0, 1, 4, 5, 8] [0, 1, 3, 4, 0] 4 2)
    (.big [4, 5, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart21 :
    extTreeEightAffinePart21.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, 0]`. -/
def extTreeEightAffinePart22 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [5, 6, 8] [1] 2 0)
      (.big [0, 1, 5, 6, 8] [2, 3, 4] 1 0)
      (.branch
        (.big [5, 6, 7, 8] [1, 2] 3 0)
        (.big [0, 1, 5, 6, 7, 8] [2, 3, 4, 5] 1 0)
        (.big [0, 1, 2, 5, 8] [4, 3, 2, 0, 1] 2 0)
        (.big [0, 5, 6, 7, 8] [2, 4, 1, 3] 1 0)
        (.big [5, 6, 7, 8] [1, 3] 2 0))
      (.big [0, 5, 6, 8] [3, 1, 2] 1 0)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 5, 6, 8] [4, 2, 5, 3, 0, 1] 2 0)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 6, 7, 8] [5, 1, 0, 3, 2, 4, 1, 6] 2 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 1, 0, 3, 2, 6, 1, 5, 7, 4, 8, 6, 2, 1] 8 2)
        (.big [0, 1, 2, 5, 6, 7, 8] [4, 3, 2, 0, 5, 2, 1, 6, 0] 6 5)
        (.big [1, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [1, 7, 8] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 5, 6, 8] [4, 2, 0, 5, 1, 6, 0, 6] 3 0)
        (.big [0, 1, 3, 5, 6, 7, 8] [3, 4, 2, 0, 5, 1, 6, 0] 6 4)
        (.big [1, 6, 7, 8] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [1, 6, 8] [0, 2, 1] 2 0))
    (.branch
      (.big [1, 6, 8] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 5, 8] [4, 5, 0, 3, 1, 2, 4] 1 0)
        (.big [1, 6, 7, 8] [2, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 5, 7, 8] [0, 1, 2, 4, 0] 4 3)
        (.big [0, 1, 5, 6, 8] [1, 0, 4, 2, 1] 3 2)
        (.big [0, 1, 5, 6, 7, 8] [1, 0, 2, 3, 5] 4 1)
        (.big [5, 6, 7, 8] [0, 1] 3 2))
      (.big [0, 1, 5, 6, 8] [1, 0, 2, 4] 3 1)
      (.big [5, 6, 8] [0] 2 1))
    (.big [0, 1, 5, 8] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart22 :
    extTreeEightAffinePart22.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, 1]`. -/
def extTreeEightAffinePart23 : ExtTree :=
  .branch
    (.big [0, 5, 8] [1, 2] 1 0)
    (.big [0, 1, 4, 5, 8] [1, 0, 3, 4, 1] 4 2)
    (.branch
      (.big [5, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 5, 6, 7, 8] [3, 5, 2, 4, 0, 1] 4 0)
        (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 6, 7, 8] [6, 2, 4, 0, 1, 5, 3, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 8] [0, 3, 1, 0, 2, 5, 6, 0, 4] 5 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 5, 2, 6, 0, 1, 4, 7] 8 0)
        (.big [1, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [7, 2, 5, 4, 6, 3, 1] 7 0)
        (.big [0, 1, 5, 6, 7, 8] [1, 5, 2, 0, 3, 1] 4 3)
        (.big [1, 6, 7, 8] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [1, 6, 8] [0, 2, 1] 2 0))
    (.branch
      (.big [4, 6, 8] [2, 1] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [4, 6, 7, 8] [2, 3, 1] 3 0)
        (.big [0, 1, 2, 5, 8] [4, 2, 3, 1, 0, 4] 2 0)
        (.big [4, 6, 7, 8] [2, 1, 3, 2] 3 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 5, 7, 8] [0, 1, 2, 4, 0] 4 3)
        (.big [0, 1, 5, 6, 8] [1, 0, 4, 2, 1] 3 2)
        (.big [0, 1, 5, 6, 7, 8] [1, 0, 2, 3, 5] 4 1)
        (.big [5, 6, 7, 8] [0, 1] 3 2))
      (.big [0, 1, 5, 6, 8] [1, 0, 2, 4] 3 1)
      (.big [5, 6, 8] [0] 2 1))
    (.big [0, 1, 5, 8] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart23 :
    extTreeEightAffinePart23.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0]`. -/
def extTreeEightAffinePart24 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    extTreeEightAffinePart21
    extTreeEightAffinePart22
    extTreeEightAffinePart23
    (.big [1, 4, 8] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart24 :
    extTreeEightAffinePart24.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart21
    check_extTreeEightAffinePart22
    check_extTreeEightAffinePart23
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 1]`. -/
def extTreeEightAffinePart25 : ExtTree :=
  .branch
    (.big [1, 4, 8] [2, 1] 2 0)
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 5, 8] [1, 0, 2, 4, 5] 3 1)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 5, 6, 7, 8] [3, 5, 2, 1, 0, 1] 4 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [7, 2, 4, 0, 3, 1, 6] 5 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [2, 0, 5, 4, 1, 3, 0, 6] 4 0)
          (.big [0, 1, 2, 3, 5, 8] [1, 0, 5, 2, 4, 1, 3] 4 1)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 3, 5, 6, 8] [1, 3, 5, 0, 4, 1, 4] 2 1)
          (.big [0, 1, 2, 5, 6, 8] [3, 4, 5, 0, 2, 4, 1] 4 2)
          (.big [4, 6, 7, 8] [1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [4, 6, 8] [2, 1] 2 0))
      (.big [0, 1, 4, 5, 8] [0, 1, 3, 4, 0] 4 2)
      (.big [4, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 8] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 5, 8] [1, 0, 2, 4, 5] 3 1)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [6, 5, 3, 4, 1, 2] 5 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [5, 2, 3, 4, 0, 1, 3] 5 1)
          (.big [0, 1, 2, 3, 5, 6, 8] [2, 3, 4, 0, 6, 5, 3, 1] 5 3)
          (.big [0, 1, 2, 3, 4, 8] [2, 3, 0, 5, 4, 3, 1] 4 3)
          (.big [1, 7, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 7, 8] [5, 3, 2, 1, 0, 4, 5] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 4, 5, 0, 3, 7, 6, 5] 3 1)
          (.big [1, 6, 7, 8] [0, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [1, 6, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 6, 8] [2, 1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [3, 6, 7, 8] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [3, 2, 6, 4, 1, 5] 6 0)
          (.big [3, 6, 7, 8] [2, 1, 3, 2] 3 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 5, 7, 8] [0, 1, 2, 4, 0] 4 3)
          (.big [0, 1, 5, 6, 8] [1, 0, 4, 2, 1] 3 2)
          (.big [0, 1, 5, 6, 7, 8] [1, 0, 2, 3, 5] 4 1)
          (.big [5, 6, 7, 8] [0, 1] 3 2))
        (.big [0, 1, 5, 6, 8] [1, 0, 2, 4] 3 1)
        (.big [5, 6, 8] [0] 2 1))
      (.big [0, 1, 5, 8] [0, 1, 2] 3 0))
    (.big [1, 3, 4, 8] [0, 1, 3, 2] 3 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart25 :
    extTreeEightAffinePart25.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]`. -/
def extTreeEightAffinePart26 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightAffinePart20
    extTreeEightAffinePart24
    extTreeEightAffinePart25
    (.big [1, 3, 8] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]` is correct. -/
theorem check_extTreeEightAffinePart26 :
    extTreeEightAffinePart26.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart20
    check_extTreeEightAffinePart24
    check_extTreeEightAffinePart25
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, 1]`. -/
def extTreeEightAffinePart27 : ExtTree :=
  .branch
    (.big [1, 3, 8] [2, 1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [1, 3, 4, 8] [2, 3, 1] 3 0)
      (.branch
        (.big [0, 5, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 8] [0, 1, 2, 4] 3 0)
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 8] [0, 1, 2, 4, 5] 3 0)
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [0, 1, 2, 7, 8] [0, 1, 2, 4, 0] 4 3)
            (.big [0, 1, 2, 5, 6, 8] [2, 5, 0, 4, 3, 2, 1] 3 2)
            (.big [0, 1, 2, 7, 8] [4, 3, 1, 2, 4, 0] 4 3)
            (.big [3, 7, 8] [2, 1] 2 0))
          (.branch
            (.big [2, 7, 8] [2, 1] 2 0)
            (.big [0, 1, 2, 7, 8] [0, 1, 2, 4, 0] 4 3)
            (.big [0, 1, 2, 5, 6, 8] [3, 5, 4, 1, 2] 5 0)
            (.big [3, 6, 7, 8] [1, 3, 2] 3 0)
            (.big [6, 7, 8] [0] 2 1))
          (.big [3, 6, 8] [2, 1] 2 0))
        (.big [0, 1, 2, 5, 8] [0, 1, 2, 3] 4 0)
        (.big [3, 5, 8] [2, 1] 2 0))
      (.big [1, 3, 4, 8] [2, 1, 3, 2] 3 0)
      (.big [3, 4, 8] [2] 1 0))
    (.big [0, 1, 2, 3, 8] [1, 0, 4, 2, 1] 3 2)
    (.big [0, 1, 2, 3, 8] [1, 0, 2, 4] 3 1)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1, 1]` is correct. -/
theorem check_extTreeEightAffinePart27 :
    extTreeEightAffinePart27.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1]`. -/
def extTreeEightAffinePart28 : ExtTree :=
  .branch
    (.big [0, 2, 8] [1, 2] 1 0)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 2, 3, 8] [2, 3, 4] 1 0)
      (.big [0, 1, 2, 3, 8] [2, 3, 4, 0, 1] 3 0)
      (.big [0, 2, 3, 8] [3, 1, 2] 1 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightAffinePart26
    extTreeEightAffinePart27
    (.big [0, 1, 2, 8] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeEightAffinePart28 :
    extTreeEightAffinePart28.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightAffinePart26
    check_extTreeEightAffinePart27
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeEightAffinePart29 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1, 2] 1 0)
    extTreeEightAffinePart7
    extTreeEightAffinePart19
    extTreeEightAffinePart28
    (.big [0, 1, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeEightAffinePart29 :
    extTreeEightAffinePart29.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart7
    check_extTreeEightAffinePart19
    check_extTreeEightAffinePart28
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -2]`. -/
def extTreeEightAffinePart30 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [1, 2] 3 0)
    (.big [0, 1, 2, 8] [1, 2, 3] 1 0)
    (.branch
      (.big [1, 3, 8] [0, 2] 1 0)
      (.big [1, 3, 8] [0, 2, 0] 2 1)
      (.branch
        (.big [1, 4, 8] [0, 2] 1 0)
        (.big [1, 4, 8] [0, 2, 0] 2 1)
        (.branch
          (.big [0, 1, 5, 8] [1, 2] 3 0)
          (.big [0, 1, 5, 8] [1, 2, 3] 1 0)
          (.branch
            (.big [1, 6, 8] [0, 2] 1 0)
            (.big [1, 6, 8] [0, 2, 0] 2 1)
            (.branch
              (.big [1, 7, 8] [0, 2] 1 0)
              (.big [1, 7, 8] [0, 2, 0] 2 1)
              (.big [0, 1, 2, 5, 6, 7, 8] [4, 2, 0, 6, 3, 2, 1, 3] 5 1)
              (.big [1, 7, 8] [2, 0] 2 1)
              (.big [1, 7, 8] [2] 1 0))
            (.big [1, 6, 8] [2, 0] 2 1)
            (.big [1, 6, 8] [2] 1 0))
          (.big [0, 1, 5, 8] [3, 0] 2 1)
          (.big [0, 5, 8] [0] 2 1))
        (.big [1, 4, 8] [2, 0] 2 1)
        (.big [1, 4, 8] [2] 1 0))
      (.big [1, 3, 8] [2, 0] 2 1)
      (.big [1, 3, 8] [2] 1 0))
    (.big [0, 1, 2, 8] [3, 0] 2 1)
    (.big [0, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -2]` is correct. -/
theorem check_extTreeEightAffinePart30 :
    extTreeEightAffinePart30.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]`. -/
def extTreeEightAffinePart31 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.big [0, 1, 2, 3, 8] [1, 3, 2, 4] 2 0)
    (.branch
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 4, 8] [1, 3, 4, 2, 5] 2 0)
      (.branch
        (.big [0, 1, 2, 5, 8] [1, 2, 3] 4 0)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [0, 1, 2, 5, 6, 8] [1, 2, 3, 4] 5 0)
          (.branch
            (.big [5, 6, 7, 8] [1, 2] 3 0)
            (.big [0, 1, 2, 5, 6, 7, 8] [1, 2, 3, 4, 5] 6 0)
            (.big [0, 1, 2, 3, 5, 8] [1, 2, 4, 3, 0, 5] 3 0)
            (.big [0, 1, 2, 5, 6, 7, 8] [1, 2, 3, 4, 6] 5 0)
            (.big [5, 6, 7, 8] [1, 3] 2 0))
          (.big [0, 1, 2, 5, 6, 8] [1, 2, 3, 5] 4 0)
          (.big [5, 6, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 8] [1, 2] 1 0)
          (.branch
            (.big [6, 7, 8] [1] 2 0)
            (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 3, 5, 6, 8] [5, 3, 2, 4, 1, 0, 6, 0] 6 3)
            (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
            (.big [6, 7, 8] [2] 1 0))
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8] [6, 4, 3, 2, 5, 1, 3, 0, 7] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 4, 5, 1, 0, 3, 5, 6, 1, 4, 6, 0, 3, 8, 6, 7, 0] 8 3)
            (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 5, 7, 4, 1, 3, 0, 6] 3 0)
            (.big [2, 7, 8] [2, 1] 2 0))
          (.branch
            (.big [0, 7, 8] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 5, 6, 8] [2, 6, 4, 3, 1, 0, 5] 3 0)
            (.big [0, 5, 6, 7, 8] [0, 1, 2, 4] 3 2)
            (.big [0, 5, 6, 7, 8] [0, 1, 2] 4 3)
            (.big [6, 7, 8] [0] 2 1))
          (.big [0, 5, 6, 8] [0, 1] 3 2))
        (.branch
          (.big [0, 5, 6, 8] [0, 3] 2 1)
          (.branch
            (.big [6, 7, 8] [1] 2 0)
            (.big [0, 5, 6, 7, 8] [0, 3, 4] 2 1)
            (.big [0, 1, 2, 3, 5, 8] [1, 4, 2, 0, 5, 3, 4] 5 0)
            (.big [0, 5, 7, 8] [0, 1, 3, 1] 3 2)
            (.big [6, 7, 8] [2] 1 0))
          (.big [0, 5, 6, 8] [0, 1, 3] 2 1)
          (.big [0, 5, 6, 8] [0, 1] 3 2)
          (.big [5, 6, 8] [0] 2 1))
        (.big [0, 5, 8] [0] 2 1))
      (.big [0, 1, 2, 3, 4, 8] [1, 3, 5, 2, 4] 2 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0))
    (.big [0, 1, 2, 3, 8] [1, 4, 2, 3] 2 0)
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]` is correct. -/
theorem check_extTreeEightAffinePart31 :
    extTreeEightAffinePart31.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, -1]`. -/
def extTreeEightAffinePart32 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 1, 5, 8] [1, 2, 3] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 1, 5, 6, 8] [1, 3, 2, 4] 2 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 4, 2, 5] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [3, 2, 5, 1, 4, 0, 6] 4 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 5, 2, 4] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 1, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 6, 1, 8, 7, 4, 5, 2, 3, 0] 6 3)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 7, 8, 4, 5, 2, 1, 6, 8, 5, 3] 8 0)
          (.next .affineE₈ [0, 1, 8, 2, 5, 6, 7] [8, 2, 0, 1, 5, 6, 7, 3, 4])
          (.big [0, 3, 5, 6, 7, 8] [0, 2, 3, 5, 4] 5 1)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.big [0, 3, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 3, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart32 :
    extTreeEightAffinePart32.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]`. -/
def extTreeEightAffinePart33 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [0, 1, 5, 8] [1, 2, 3] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 1, 5, 6, 8] [1, 3, 2, 4] 2 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 4, 2, 5] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [3, 4, 2, 5, 1, 0, 6, 7, 0] 7 2)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 5, 2, 4] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 1, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 4, 2, 7, 8, 1, 5, 3, 8, 6] 8 0)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.next .ellipticE₇ [0, 1, 8, 2, 4, 7, 3] [2, 5, 4, 8, 0, 1, 7, 3, 6])
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 0, 3, 6, 8, 3, 1, 2, 7, 0, 8, 3, 5, 2, 5] 4 2)
          (.big [0, 4, 5, 6, 7, 8] [0, 2, 3, 5, 4] 5 1)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [0, 4, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.big [0, 1, 5, 8] [1, 2, 3] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 1, 5, 6, 8] [1, 3, 2, 4] 2 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 4, 2, 5] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 6, 1, 5, 6, 0, 2, 5, 8, 3, 1, 2, 1, 0, 1, 7, 2, 4] 8 7)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 5, 2, 4] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 1, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.next .affineE₈ [0, 1, 8, 2, 3, 4, 5] [8, 5, 0, 1, 2, 3, 4, 6, 7])
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [5, 0, 6, 2, 1, 3, 0, 2, 5, 7, 2, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 6, 0, 1, 2, 7, 3, 6, 8, 0, 4, 3] 8 0)
          (.big [0, 2, 5, 6, 7, 8] [2, 3, 0, 4, 1, 5] 4 0)
          (.big [1, 7, 8] [2, 1] 2 0))
        (.big [0, 2, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 2, 5, 8] [0, 1, 2, 3] 2 0)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.big [4, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8] [2, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 1, 8, 6, 5, 2, 7, 0, 4] 7 0)
          (.big [0, 1, 5, 6, 7, 8] [1, 3, 5, 2, 4] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 1, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.big [0, 2, 3, 4, 6, 8] [0, 1, 2, 5, 3] 5 4)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 7, 8] [0, 1, 2, 5, 3] 5 4)
          (.big [0, 2, 3, 4, 5, 6, 8] [4, 0, 2, 1, 5, 6, 3] 6 5)
          (.big [0, 2, 3, 4, 5, 8] [1, 0, 2, 4, 5, 3] 5 4)
          (.big [1, 7, 8] [2, 1] 2 0))
        (.big [0, 2, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 2, 5, 8] [0, 1, 2, 3] 2 0)
      (.big [0, 5, 8] [0] 2 1))
    (.big [1, 4, 8] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart33 :
    extTreeEightAffinePart33.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]`. -/
def extTreeEightAffinePart34 : ExtTree :=
  .branch
    (.big [0, 4, 8] [2, 1] 2 0)
    (.branch
      (.big [3, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [3, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 2, 3, 7, 8] [0, 1, 4, 2] 4 3)
          (.big [0, 1, 2, 3, 5, 6, 8] [2, 5, 1, 4, 6, 0, 3, 0] 5 3)
          (.big [0, 2, 3, 7, 8] [0, 1, 2, 4, 2] 4 3)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 1, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.big [0, 2, 3, 5, 8] [0, 1, 2, 4, 2] 4 3)
      (.big [0, 4, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.big [0, 2, 3, 4, 8] [0, 1, 2, 4] 3 2)
    (.big [0, 2, 3, 4, 8] [0, 1, 2] 4 3)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0, 1]` is correct. -/
theorem check_extTreeEightAffinePart34 :
    extTreeEightAffinePart34.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]`. -/
def extTreeEightAffinePart35 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightAffinePart32
    extTreeEightAffinePart33
    extTreeEightAffinePart34
    (.big [0, 2, 3, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]` is correct. -/
theorem check_extTreeEightAffinePart35 :
    extTreeEightAffinePart35.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart32
    check_extTreeEightAffinePart33
    check_extTreeEightAffinePart34
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]`. -/
def extTreeEightAffinePart36 : ExtTree :=
  .branch
    (.big [0, 2, 3, 8] [0, 3] 2 1)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [0, 2, 3, 4, 8] [0, 3, 4] 2 1)
      (.branch
        (.big [0, 2, 5, 8] [3, 0] 2 1)
        (.branch
          (.big [5, 6, 8] [1] 2 0)
          (.big [0, 2, 6, 8] [0, 3, 1] 3 2)
          (.branch
            (.big [0, 2, 7, 8] [0, 3] 2 1)
            (.big [0, 2, 7, 8] [0, 3, 1] 3 2)
            (.big [0, 1, 2, 5, 6, 8] [4, 1, 3, 5, 0, 2, 0] 4 2)
            (.big [0, 2, 7, 8] [0, 1, 3, 1] 3 2)
            (.big [5, 6, 7, 8] [1, 3] 2 0))
          (.big [0, 2, 6, 8] [0, 1, 3, 1] 3 2)
          (.big [5, 6, 8] [2] 1 0))
        (.big [0, 2, 5, 8] [0, 1, 2, 3] 1 0)
        (.big [0, 2, 5, 8] [0, 1, 2] 3 0)
        (.big [0, 5, 8] [0] 2 1))
      (.big [0, 2, 4, 8] [0, 1, 3, 1] 3 2)
      (.big [3, 4, 8] [2] 1 0))
    (.big [0, 2, 3, 8] [0, 1, 3] 2 1)
    (.big [0, 2, 3, 8] [0, 1] 3 2)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]` is correct. -/
theorem check_extTreeEightAffinePart36 :
    extTreeEightAffinePart36.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1]`. -/
def extTreeEightAffinePart37 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [1, 2, 3] 2 0)
    extTreeEightAffinePart31
    extTreeEightAffinePart35
    extTreeEightAffinePart36
    (.big [0, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeEightAffinePart37 :
    extTreeEightAffinePart37.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart31
    check_extTreeEightAffinePart35
    check_extTreeEightAffinePart36
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0]`. -/
def extTreeEightAffinePart38 : ExtTree :=
  .branch
    (.big [2, 3, 4, 8] [1, 2] 3 0)
    (.branch
      (.big [0, 2, 5, 8] [1, 2, 3] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 2, 5, 6, 8] [1, 3, 2, 4] 2 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [2, 3, 4, 7, 8] [2, 1, 3, 4, 0] 4 3)
          (.big [0, 2, 3, 4, 5, 6, 8] [2, 4, 3, 1, 5, 6] 1 0)
          (.big [2, 3, 4, 7, 8] [1, 2, 4, 0] 4 3)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 2, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [2, 3, 4, 6, 8] [1, 2, 3, 4, 0] 4 3)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [2, 3, 4, 7, 8] [3, 4, 1, 2, 0, 4] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 8] [5, 4, 0, 6, 7, 2, 3, 1, 5] 1 0)
          (.big [2, 3, 4, 7, 8] [1, 2, 4, 0] 4 3)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [0, 4, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.big [0, 2, 5, 8] [1, 2, 3] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [0, 2, 5, 6, 8] [1, 3, 2, 4] 2 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [2, 5, 6, 7, 8] [3, 0, 2, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 4, 3, 0, 7, 1, 5, 0, 3, 4, 0] 6 3)
          (.big [0, 2, 5, 6, 7, 8] [3, 1, 5, 2, 4] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 2, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 7, 2, 5, 3, 0, 8, 3, 6, 7, 1, 4, 5, 8, 0] 7 5)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.next .affineE₈ [8, 7, 6, 0, 1] [6, 5, 0, 1, 7, 8, 2, 3, 4])
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 5, 8, 1, 0, 3, 8, 7, 2, 7, 5, 1, 6, 2, 4, 6, 8, 7, 4, 3] 7 6)
          (.big [0, 1, 3, 5, 6, 7, 8] [0, 2, 4, 3, 1, 6, 5] 6 1)
          (.big [2, 7, 8] [2, 1] 2 0))
        (.big [0, 1, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 1, 5, 8] [0, 1, 2, 3] 2 0)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.big [4, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8] [2, 3, 4, 1] 4 0)
          (.big [0, 2, 3, 4, 5, 8] [4, 5, 2, 1, 3] 1 0)
          (.big [4, 5, 6, 7, 8] [4, 2, 0, 3, 1] 4 3)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [0, 2, 5, 6, 8] [1, 4, 2, 3] 2 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [2, 3, 4, 6, 8] [4, 1, 3, 2, 0] 3 2)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [2, 3, 4, 7, 8] [4, 1, 3, 0, 2] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 3, 6, 1, 5, 4, 8, 2, 0, 4, 0] 7 4)
          (.big [2, 3, 4, 7, 8] [1, 4, 3, 0, 2] 3 0)
          (.big [2, 7, 8] [2, 1] 2 0))
        (.big [0, 1, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 1, 5, 8] [0, 1, 2, 3] 2 0)
      (.big [0, 5, 8] [0] 2 1))
    (.big [2, 3, 4, 8] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 0]` is correct. -/
theorem check_extTreeEightAffinePart38 :
    extTreeEightAffinePart38.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, -1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 1]`. -/
def extTreeEightAffinePart39 : ExtTree :=
  .branch
    (.big [0, 4, 8] [2, 1] 2 0)
    (.branch
      (.big [3, 5, 8] [2, 1] 2 0)
      (.big [2, 3, 5, 8] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.big [2, 3, 6, 8] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [2, 3, 7, 8] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [4, 0, 2, 5, 1, 7, 4, 3, 1, 3] 6 1)
          (.big [2, 3, 7, 8] [1, 0, 3, 1] 3 2)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [0, 4, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.big [2, 3, 4, 8] [3, 1, 0] 2 1)
    (.big [2, 3, 4, 8] [1, 3] 2 0)
    (.big [3, 4, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1, 1]` is correct. -/
theorem check_extTreeEightAffinePart39 :
    extTreeEightAffinePart39.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]`. -/
def extTreeEightAffinePart40 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.branch
      (.big [3, 4, 8] [1] 2 0)
      (.big [2, 3, 4, 8] [1, 2] 3 0)
      (.big [2, 3, 4, 8] [1, 2, 0, 3] 2 0)
      (.big [2, 3, 4, 8] [1, 3] 2 0)
      (.big [3, 4, 8] [2] 1 0))
    extTreeEightAffinePart38
    extTreeEightAffinePart39
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart40 :
    extTreeEightAffinePart40.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightAffinePart38
    check_extTreeEightAffinePart39
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]`. -/
def extTreeEightAffinePart41 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1] 2 0)
    (.big [2, 3, 4, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 5, 8] [0, 2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [3, 5, 6, 8] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [3, 5, 6, 7, 8] [0, 2, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 6, 5, 2, 4, 8, 0, 2, 5, 6, 7, 1, 5, 2, 8, 4, 0] 8 1)
          (.big [3, 5, 6, 7, 8] [4, 2, 0, 1, 3] 4 1)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [3, 5, 6, 8] [1, 2, 3, 1] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.next .ellipticE₇ [1, 0, 8, 2, 5] [1, 8, 0, 2, 6, 7, 5, 3, 4])
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 7, 8] [0, 3, 1, 6, 2, 0, 4, 6] 5 2)
          (.big [0, 1, 2, 5, 6, 8] [0, 2, 3, 1, 5, 4, 0, 5] 2 0)
          (.big [0, 3, 5, 6, 7, 8] [0, 2, 3, 5, 4] 5 1)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.big [0, 3, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 3, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.big [2, 3, 4, 8] [3, 1, 2] 1 0)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, -1]` is correct. -/
theorem check_extTreeEightAffinePart41 :
    extTreeEightAffinePart41.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]`. -/
def extTreeEightAffinePart42 : ExtTree :=
  .branch
    (.big [3, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [0, 2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8] [0, 4, 2, 1, 3, 4] 3 0)
          (.next .affineE₈ [8, 4, 3, 0, 1] [3, 2, 0, 1, 4, 8, 5, 6, 7])
          (.big [4, 5, 6, 7, 8] [2, 4, 0, 1, 3] 4 1)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [4, 5, 6, 8] [1, 2, 3, 1] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 4, 5, 8] [0, 4, 2, 1, 5, 0] 5 3)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 7, 8] [0, 6, 2, 3, 5, 1, 4] 6 2)
          (.big [0, 1, 2, 4, 5, 8] [0, 1, 2, 4, 5, 0] 5 3)
          (.big [0, 4, 5, 6, 7, 8] [0, 2, 3, 5, 4] 5 1)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [0, 4, 5, 6, 8] [0, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 4, 5, 8] [0, 3, 2] 3 1)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [5, 6, 8] [1] 2 0)
        (.big [5, 6, 8] [1, 0, 2] 1 0)
        (.big [5, 6, 8] [2] 1 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [5, 6, 7, 8] [1, 2, 0, 3] 2 0)
          (.big [5, 6, 7, 8] [1, 3] 2 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [6, 2, 0, 7, 5, 4, 3, 1, 2] 4 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 0, 6, 3, 5, 0, 4, 8, 6, 1, 7, 3, 0, 2, 8, 5, 3] 8 2)
          (.big [0, 1, 2, 3, 5, 6, 7, 8] [2, 0, 5, 6, 3, 7, 4, 2, 6, 0, 1] 6 4)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.branch
          (.big [0, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 6, 8] [2, 1, 0, 4, 3, 2, 1, 6, 5, 3] 5 2)
          (.big [5, 6, 7, 8] [3, 1, 0] 2 1)
          (.big [5, 6, 7, 8] [1, 3] 2 0)
          (.big [6, 7, 8] [0] 2 1))
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [5, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 8] [5, 2, 0, 3, 5, 6, 1, 4, 3] 6 1)
          (.big [5, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 7, 8] [0, 4, 1, 2, 3, 6, 0] 6 5)
          (.big [0, 1, 2, 5, 6, 8] [0, 4, 3, 2, 1, 5, 0, 5] 4 0)
          (.big [0, 2, 5, 6, 7, 8] [0, 3, 2, 1, 5, 4] 5 1)
          (.big [0, 5, 6, 7, 8] [0, 1, 2] 4 3))
        (.big [0, 1, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 1, 2, 5, 8] [0, 1, 2, 3] 4 0)
      (.big [0, 5, 8] [0] 2 1))
    (.branch
      (.big [4, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [5, 6, 8] [1] 2 0)
        (.big [4, 5, 6, 8] [2, 3, 1] 3 0)
        (.branch
          (.big [5, 6, 7, 8] [1, 2] 3 0)
          (.big [4, 5, 6, 7, 8] [2, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 6, 8] [0, 5, 3, 1, 2, 6, 4] 6 1)
          (.big [4, 5, 6, 7, 8] [4, 2, 3, 0, 1] 4 3)
          (.big [5, 6, 7, 8] [1, 3] 2 0))
        (.big [4, 5, 6, 8] [2, 1, 3, 2] 3 0)
        (.big [5, 6, 8] [2] 1 0))
      (.branch
        (.big [5, 6, 8] [1, 2] 1 0)
        (.big [0, 2, 3, 4, 6, 8] [0, 1, 2, 5, 3] 5 4)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 7, 8] [0, 1, 2, 5, 3] 5 4)
          (.big [0, 1, 2, 3, 4, 8] [0, 3, 2, 1, 5, 4] 5 1)
          (.big [0, 4, 5, 6, 7, 8] [0, 3, 1, 2, 5, 4] 5 1)
          (.big [0, 5, 6, 7, 8] [0, 1, 2] 4 3))
        (.big [0, 1, 5, 6, 8] [0, 1, 2, 4, 3] 4 1)
        (.big [0, 5, 6, 8] [0, 1] 3 2))
      (.big [0, 1, 2, 5, 8] [0, 1, 2, 3] 4 0)
      (.big [0, 5, 8] [0] 2 1))
    (.big [0, 2, 3, 4, 8] [0, 1, 2] 4 3)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart42 :
    extTreeEightAffinePart42.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]`. -/
def extTreeEightAffinePart43 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightAffinePart41
    extTreeEightAffinePart42
    (.big [0, 1, 2, 3, 8] [0, 1, 2, 4, 3] 4 1)
    (.big [0, 2, 3, 8] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]` is correct. -/
theorem check_extTreeEightAffinePart43 :
    extTreeEightAffinePart43.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart41
    check_extTreeEightAffinePart42
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0]`. -/
def extTreeEightAffinePart44 : ExtTree :=
  .branch
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [2, 3, 8] [1] 2 0)
      (.big [2, 3, 8] [1, 0, 2] 1 0)
      (.big [2, 3, 8] [2] 1 0)
      (.big [2, 3, 8] [2] 1 0))
    extTreeEightAffinePart40
    extTreeEightAffinePart43
    (.big [0, 1, 2, 8] [0, 1, 2, 3] 2 0)
    (.big [0, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeEightAffinePart44 :
    extTreeEightAffinePart44.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart40
    check_extTreeEightAffinePart43
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 1]`. -/
def extTreeEightAffinePart45 : ExtTree :=
  .branch
    (.big [0, 1, 2, 8] [3, 0] 2 1)
    (.branch
      (.big [2, 3, 8] [1] 2 0)
      (.big [0, 1, 3, 8] [0, 3, 1] 3 2)
      (.branch
        (.big [0, 1, 4, 8] [0, 3] 2 1)
        (.big [0, 1, 4, 8] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 1, 5, 8] [3, 0] 2 1)
          (.branch
            (.big [5, 6, 8] [1] 2 0)
            (.big [0, 1, 6, 8] [0, 3, 1] 3 2)
            (.branch
              (.big [0, 1, 7, 8] [0, 3] 2 1)
              (.big [0, 1, 7, 8] [0, 3, 1] 3 2)
              (.big [0, 1, 2, 5, 6, 8] [3, 5, 2, 1, 0, 1] 4 0)
              (.big [0, 1, 7, 8] [0, 1, 3, 1] 3 2)
              (.big [5, 6, 7, 8] [1, 3] 2 0))
            (.big [0, 1, 6, 8] [0, 1, 3, 1] 3 2)
            (.big [5, 6, 8] [2] 1 0))
          (.big [0, 1, 5, 8] [0, 1, 2, 3] 1 0)
          (.big [0, 1, 5, 8] [0, 1, 2] 3 0)
          (.big [0, 5, 8] [0] 2 1))
        (.big [0, 1, 4, 8] [0, 1, 3, 1] 3 2)
        (.big [2, 3, 4, 8] [1, 3] 2 0))
      (.big [0, 1, 3, 8] [0, 1, 3, 1] 3 2)
      (.big [2, 3, 8] [2] 1 0))
    (.big [0, 1, 2, 8] [0, 1, 2, 3] 1 0)
    (.big [0, 1, 2, 8] [0, 1, 2] 3 0)
    (.big [0, 2, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeEightAffinePart45 :
    extTreeEightAffinePart45.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeEightAffinePart46 : ExtTree :=
  .branch
    extTreeEightAffinePart30
    extTreeEightAffinePart37
    extTreeEightAffinePart44
    extTreeEightAffinePart45
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeEightAffinePart46 :
    extTreeEightAffinePart46.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeEightAffinePart30
    check_extTreeEightAffinePart37
    check_extTreeEightAffinePart44
    check_extTreeEightAffinePart45
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeEightAffinePart47 : ExtTree :=
  .branch
    (.big [0, 1, 8] [2] 1 0)
    (.branch
      (.big [0, 2, 8] [2] 1 0)
      (.branch
        (.big [2, 3, 8] [1] 2 0)
        (.big [0, 2, 3, 8] [2, 3] 1 0)
        (.branch
          (.big [0, 4, 8] [2] 1 0)
          (.big [0, 4, 8] [2, 0] 2 1)
          (.branch
            (.big [0, 5, 8] [2] 1 0)
            (.branch
              (.big [5, 6, 8] [1] 2 0)
              (.big [0, 5, 6, 8] [2, 3] 1 0)
              (.branch
                (.big [0, 7, 8] [2] 1 0)
                (.big [0, 7, 8] [2, 0] 2 1)
                (.next .ellipticE₇ [] [8, 0, 1, 2, 3, 4, 5, 6, 7])
                (.big [0, 7, 8] [0, 2, 0] 2 1)
                (.big [0, 7, 8] [0, 2] 1 0))
              (.big [0, 6, 8] [0, 2, 0] 2 1)
              (.big [5, 6, 8] [2] 1 0))
            (.big [0, 5, 8] [0, 2] 1 0)
            (.big [0, 5, 8] [0] 2 1)
            (.big [0, 5, 8] [0] 2 1))
          (.big [0, 4, 8] [0, 2, 0] 2 1)
          (.big [0, 4, 8] [0, 2] 1 0))
        (.big [0, 3, 8] [0, 2, 0] 2 1)
        (.big [2, 3, 8] [2] 1 0))
      (.big [0, 2, 8] [0, 2] 1 0)
      (.big [0, 2, 8] [0] 2 1)
      (.big [0, 2, 8] [0] 2 1))
    (.big [0, 1, 8] [0, 2] 1 0)
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeEightAffinePart47 :
    extTreeEightAffinePart47.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type affine `E₇`. -/
def extTreeEightAffine : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1, 0, 2] 1 0)
      (.big [0, 1, 8] [2] 1 0)
      (.big [0, 1, 8] [2] 1 0))
    extTreeEightAffinePart1
    extTreeEightAffinePart29
    extTreeEightAffinePart46
    extTreeEightAffinePart47

/-- The certificate for the one-vertex extensions of type affine `E₇` is correct. -/
theorem check_extTreeEightAffine :
    extTreeEightAffine.check (repRows .affineE₇)
      (ExceptionalType.rank .affineE₇) [.affineE₈, .ellipticE₇] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightAffinePart1
    check_extTreeEightAffinePart29
    check_extTreeEightAffinePart46
    check_extTreeEightAffinePart47

end Cluster.Quiv
